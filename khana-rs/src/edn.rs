//! The part of EDN the khana's door speaks.

use std::cmp::Ordering;

/// Declared in the order khana sorts kinds in (nil, boolean, number, string, keyword, uuid, vector, …),
/// so the derived `Ord` follows its `value-compare`, except between numbers: use `compare` for the order of values.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Nil,
    Bool(bool),
    Int(i64),
    Float(Float),
    Str(String),
    Kw(String),
    Sym(String),
    Uuid(String),
    Vector(Vec<Value>),
    List(Vec<Value>),
    Map(Vec<(Value, Value)>),
    Set(Vec<Value>),
}

/// A double as a value: equal only to the same double (NaN to NaN, but 0.0 not to -0.0), as Racket's `equal?`.
#[derive(Clone, Copy, Debug)]
pub struct Float(pub f64);

impl Float {
    fn bits(self) -> u64 {
        if self.0.is_nan() {
            u64::MAX
        } else {
            let b = self.0.to_bits();
            if b >> 63 == 1 { !b } else { b | 1 << 63 }
        }
    }
}
impl PartialEq for Float {
    fn eq(&self, other: &Float) -> bool {
        self.bits() == other.bits()
    }
}
impl Eq for Float {}
impl Ord for Float {
    fn cmp(&self, other: &Float) -> Ordering {
        self.bits().cmp(&other.bits())
    }
}
impl PartialOrd for Float {
    fn partial_cmp(&self, other: &Float) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub fn sym(s: &str) -> Value {
    Value::Sym(s.to_string())
}

pub fn kw(s: &str) -> Value {
    Value::Kw(s.to_string())
}

impl Value {
    /// Where a number falls among all of them, whatever its kind: the nearest double, then what a long has beyond it.
    pub fn number(&self) -> Option<(u64, u16)> {
        let (near, rest) = match *self {
            Value::Int(n) => (n as f64, (i128::from(n) - (n as f64) as i128) as i64),
            // -0.0 is the same number as 0.0
            Value::Float(Float(d)) => (if d == 0.0 { 0.0 } else { d }, 0),
            _ => return None,
        };
        Some((Float(near).bits(), (rest + 0x8000) as u16))
    }
    /// The order of values (khana/edn.rkt `value-compare`): numbers by what they are, so 1 and 1.0 tie.
    pub fn compare(&self, other: &Value) -> Ordering {
        match (self, other) {
            (Value::Vector(a), Value::Vector(b)) | (Value::List(a), Value::List(b)) => a
                .iter()
                .zip(b)
                .map(|(x, y)| x.compare(y))
                .find(|o| o.is_ne())
                .unwrap_or_else(|| a.len().cmp(&b.len())),
            _ => match (self.number(), other.number()) {
                (Some(a), Some(b)) => a.cmp(&b),
                _ => self.cmp(other),
            },
        }
    }
    /// The value of the keyword `k` in a map.
    pub fn get(&self, k: &str) -> Option<&Value> {
        match self {
            Value::Map(m) => m.iter().find(|(x, _)| matches!(x, Value::Kw(s) if s == k)).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn items(&self) -> Result<&[Value], String> {
        match self {
            Value::Vector(v) | Value::List(v) => Ok(v),
            other => Err(format!("a sequence was expected, not {}", write(other))),
        }
    }
    pub fn int(&self) -> Result<i64, String> {
        match self {
            Value::Int(n) => Ok(*n),
            other => Err(format!("a long was expected, not {}", write(other))),
        }
    }
    pub fn keyword(&self) -> Result<&str, String> {
        match self {
            Value::Kw(s) => Ok(s),
            other => Err(format!("a keyword was expected, not {}", write(other))),
        }
    }
}

pub fn read(text: &str) -> Result<Value, String> {
    let mut p = Parser { s: text, i: 0 };
    let v = p.value()?;
    p.skip();
    if p.i < p.s.len() {
        return Err("text after the value".into());
    }
    Ok(v)
}

/// `read` for the text an index holds, which `write` made: whole numbers and strings with nothing escaped are
/// most of it, and a scan reads one for every row.
pub fn stored(text: &str) -> Result<Value, String> {
    let b = text.as_bytes();
    if b.first().is_some_and(|c| c.is_ascii_digit() || *c == b'-') {
        if let Ok(n) = text.parse() {
            return Ok(Value::Int(n));
        }
    }
    if let [b'"', inside @ .., b'"'] = b {
        if !inside.iter().any(|&c| c == b'"' || c == b'\\') {
            return Ok(Value::Str(text[1..text.len() - 1].to_string()));
        }
    }
    read(text)
}

struct Parser<'a> {
    s: &'a str,
    i: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<char> {
        self.s[self.i..].chars().next()
    }
    fn next(&mut self) -> Result<char, String> {
        let c = self.peek().ok_or("the text ends inside a value")?;
        self.i += c.len_utf8();
        Ok(c)
    }
    fn skip(&mut self) {
        while matches!(self.peek(), Some(c) if c.is_whitespace() || c == ',') {
            self.i += 1.max(self.peek().map_or(1, char::len_utf8));
        }
    }
    fn token(&mut self) -> &'a str {
        let start = self.i;
        while let Some(c) = self.peek() {
            if c.is_whitespace() || ",()[]{}\"".contains(c) {
                break;
            }
            self.i += c.len_utf8();
        }
        &self.s[start..self.i]
    }
    fn until(&mut self, close: char) -> Result<Vec<Value>, String> {
        let mut out = Vec::new();
        loop {
            self.skip();
            if self.peek() == Some(close) {
                self.i += 1;
                return Ok(out);
            }
            out.push(self.value()?);
        }
    }
    fn string(&mut self) -> Result<String, String> {
        let mut out = String::new();
        loop {
            match self.next()? {
                '"' => return Ok(out),
                '\\' => out.push(match self.next()? {
                    'n' => '\n',
                    't' => '\t',
                    'r' => '\r',
                    'b' => '\u{8}',
                    'f' => '\u{c}',
                    'u' => {
                        let hex = self.s.get(self.i..self.i + 4).ok_or("a short \\u escape")?;
                        self.i += 4;
                        u32::from_str_radix(hex, 16).ok().and_then(char::from_u32).ok_or("a bad \\u escape")?
                    }
                    c => c,
                }),
                c => out.push(c),
            }
        }
    }
    fn value(&mut self) -> Result<Value, String> {
        self.skip();
        match self.next()? {
            '"' => Ok(Value::Str(self.string()?)),
            '[' => Ok(Value::Vector(self.until(']')?)),
            // `(hosi/kw "text")` is how `write` spells a keyword EDN cannot
            '(' if self.s[self.i..].starts_with("hosi/kw ") => {
                self.i += "hosi/kw ".len();
                match self.until(')')?.as_slice() {
                    [Value::Str(k)] => Ok(Value::Kw(k.clone())),
                    _ => Err("hosi/kw takes one string".into()),
                }
            }
            '(' => Ok(Value::List(self.until(')')?)),
            '{' => {
                let items = self.until('}')?;
                if items.len() % 2 != 0 {
                    return Err("a map with an odd number of items".into());
                }
                Ok(Value::Map(items.chunks(2).map(|c| (c[0].clone(), c[1].clone())).collect()))
            }
            ':' => Ok(Value::Kw(self.token().to_string())),
            '#' if self.s[self.i..].starts_with('#') => {
                self.i += 1;
                Ok(Value::Float(Float(match self.token() {
                    "Inf" => f64::INFINITY,
                    "-Inf" => f64::NEG_INFINITY,
                    "NaN" => f64::NAN,
                    t => return Err(format!("not implemented: ##{t}")),
                })))
            }
            '#' => {
                let tag = self.token();
                let v = self.value()?;
                match (tag, v) {
                    ("uuid", Value::Str(s)) => Ok(Value::Uuid(s.to_ascii_lowercase())),
                    ("hosi/kw", Value::Str(s)) => Ok(Value::Kw(s)),
                    (t, _) => Err(format!("not implemented: #{t}")),
                }
            }
            c => {
                self.i -= c.len_utf8();
                match self.token() {
                    // a closing bracket where a value should start: nothing was read, so a list would never end
                    "" => Err(format!("unexpected {c}")),
                    "nil" => Ok(Value::Nil),
                    "true" => Ok(Value::Bool(true)),
                    "false" => Ok(Value::Bool(false)),
                    t if t.starts_with(|c: char| c.is_ascii_digit()) || (t.len() > 1 && t.starts_with('-') && t.as_bytes()[1].is_ascii_digit()) => {
                        let number = if t.contains(['.', 'e', 'E']) {
                            t.parse().ok().map(|d| Value::Float(Float(d)))
                        } else {
                            t.parse().ok().map(Value::Int)
                        };
                        number.ok_or_else(|| format!("not implemented: the value {t}"))
                    }
                    t => Ok(Value::Sym(t.to_string())),
                }
            }
        }
    }
}

/// Whether EDN can spell the keyword as it is (khana/hosi.rkt `plain-kw?`).
fn plain(s: &str) -> bool {
    let first = |c: char| c.is_ascii_alphabetic() || "*+!_?<>=.-".contains(c);
    let part = |p: &str, more: &str| {
        let mut cs = p.chars();
        cs.next().is_some_and(first) && cs.all(|c| first(c) || c.is_ascii_digit() || more.contains(c))
    };
    match s.split_once('/') {
        None => part(s, ""),
        Some((ns, name)) => part(ns, "") && part(name, ":#"),
    }
}

fn write_string(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_to(v: &Value, out: &mut String) {
    let seq = |open: &str, close: char, xs: &[Value], out: &mut String| {
        out.push_str(open);
        for (i, x) in xs.iter().enumerate() {
            if i > 0 {
                out.push(' ');
            }
            write_to(x, out);
        }
        out.push(close);
    };
    match v {
        Value::Nil => out.push_str("nil"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Int(n) => out.push_str(&n.to_string()),
        Value::Float(Float(d)) if d.is_nan() => out.push_str("##NaN"),
        Value::Float(Float(d)) if d.is_infinite() => out.push_str(if *d > 0.0 { "##Inf" } else { "##-Inf" }),
        // Debug always writes a point or an exponent, so it reads back as a double
        Value::Float(Float(d)) => out.push_str(&format!("{d:?}")),
        Value::Str(s) => write_string(s, out),
        Value::Kw(s) if plain(s) => {
            out.push(':');
            out.push_str(s);
        }
        Value::Kw(s) => {
            out.push_str("(hosi/kw ");
            write_string(s, out);
            out.push(')');
        }
        Value::Sym(s) => out.push_str(s),
        Value::Set(xs) => seq("#{", '}', xs, out),
        Value::Uuid(s) => {
            out.push_str("#uuid ");
            write_string(s, out);
        }
        Value::Vector(xs) => seq("[", ']', xs, out),
        Value::List(xs) => seq("(", ')', xs, out),
        Value::Map(m) => {
            let flat: Vec<Value> = m.iter().flat_map(|(k, v)| [k.clone(), v.clone()]).collect();
            seq("{", '}', &flat, out)
        }
    }
}

pub fn write(v: &Value) -> String {
    let mut out = String::new();
    write_to(v, &mut out);
    out
}

#[cfg(test)]
mod stored_tests {
    #[test]
    fn stored_reads_as_read_does() {
        let texts = ["0", "-7", "9223372036854775807", "99999999999999999999", "1.5", "-0.0", "1e9", "\"\"", "\"a b\"",
            "\"a\\nb\"", "\"q\\\"q\"", "\"é\"", ":k/x", "true", "nil", "[1 \"a\"]", "##NaN", "-", "\""];
        for t in texts {
            assert_eq!(super::stored(t), super::read(t), "{t}");
        }
    }
}
