//! The Rust khana behind the comparison protocol (compare/, README.md).
//! The requests are those of khana-rkt's door; the operations themselves are in lib.rs.


use std::collections::HashMap;
use std::io::{self, BufRead, Write};
use std::rc::Rc;

use rust_khana::edn::{self, Value};
use rust_khana::store::Store;

const B64: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn base64(data: &[u8]) -> String {
    let mut out = String::new();
    for c in data.chunks(3) {
        let n = c.iter().enumerate().fold(0u32, |n, (i, &b)| n | (b as u32) << (16 - 8 * i));
        for i in 0..4 {
            out.push(if i <= c.len() { B64[(n >> (18 - 6 * i)) as usize & 63] as char } else { '=' });
        }
    }
    out
}

fn text(field: &str) -> Result<String, String> {
    let (mut bits, mut n, mut out) = (0u32, 0, Vec::new());
    for b in field.bytes().filter(|&b| b != b'=') {
        let d = B64.iter().position(|&x| x == b).ok_or("not base64")?;
        bits = bits << 6 | d as u32;
        n += 6;
        if n >= 8 {
            n -= 8;
            out.push((bits >> n) as u8);
        }
    }
    String::from_utf8(out).map_err(|e| e.to_string())
}

#[derive(Default)]
struct Khanas {
    /// recorded handle -> (path, the file)
    open: HashMap<String, (String, Rc<Store>)>,
}

impl Khanas {
    fn request(&mut self, f: &[&str]) -> Result<Value, String> {
        let field = |i: usize| f.get(i).copied().ok_or_else(|| "a short request".to_string());
        let h = field(1)?;
        match field(0)? {
            "open-file" => {
                let path = text(field(2)?)?;
                // the same file open twice is one Database
                let store = match self.open.values().find(|(p, _)| *p == path) {
                    Some((_, s)) => {
                        s.widen(&text(field(3)?)?, &text(field(4)?)?)?;
                        s.clone()
                    }
                    None => {
                        if field(6)? == "0" {
                            let _ = std::fs::remove_file(&path);
                        }
                        Rc::new(Store::open(&path, &text(field(3)?)?, &text(field(4)?)?)?)
                    }
                };
                self.open.insert(h.to_string(), (path, store));
                Ok(Value::Bool(true))
            }
            "close" => {
                if let Some((_, s)) = self.open.remove(h) {
                    s.sync()?;
                }
                Ok(Value::Bool(true))
            }
            "op" => {
                let (_, store) = self.open.get(h).ok_or("no khana with that handle")?;
                rust_khana::op(store, &edn::read(&text(field(2)?)?)?)
            }
            other => Err(format!("not implemented: {other}")),
        }
    }
}

fn main() -> io::Result<()> {
    let mut khanas = Khanas::default();
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let line = line?;
        let fields: Vec<&str> = line.split('\t').collect();
        let answer = rust_khana::answer(khanas.request(&fields));
        writeln!(out, "{}", base64(answer.as_bytes()))?;
        out.flush()?;
    }
    Ok(())
}
