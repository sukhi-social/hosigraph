"""Hand-written requests for what the recorded logs never do.  usage: python3 -I edge.py > edge"""
import base64

def b(s): return base64.b64encode(s.encode()).decode()
def open_(h, existed, schema, path="/edge/a"): print("\t".join(["open-file", str(h), b(path), b(schema), b("long"), "0", str(existed)]))
def op(h, req): print("\t".join(["op", str(h), b(req)]))
def close(h): print(f"close\t{h}")
def tx(*ops, h=1): op(h, "{:op :transact :ops [%s]}" % " ".join(ops))
def add(e, a, v): return f"[:db/add {e} {a} {v}]"
def cut(e, a, v): return f"[:db/retract {e} {a} {v}]"
def see(*es, h=1): op(h, "{:op :entities :es [%s]}" % " ".join(map(str, es)))
def find(a, *vs, h=1): op(h, "{:op :lookup :a %s :vs [%s]}" % (a, " ".join(vs)))

SCHEMA = """{:u {:db/unique :db.unique/value} :i {:db/unique :db.unique/identity} :m {:db/cardinality :db.cardinality/many}
 :one {:db/valueType :db.type/long} :r {:db/valueType :db.type/ref} :t {:db/tupleAttrs [:one :r] :db/unique :db.unique/value}}"""
open_(1, 0, SCHEMA)
# cardinality one replaces; the same again and a retract of what is not there change nothing
tx(add(10, ":s", '"x"'), add(10, ":s", '"y"')); see(10)
tx(add(10, ":s", '"y"'), cut(10, ":s", '"zzz"'), cut(99, ":s", '"y"')); see(10, 99)
# many values, and their order
tx(*[add(11, ":m", v) for v in ["3", "-7", "0", '"b"', '"B"', '"a"', '"é"', '"あ"', '"ab"', "true", "false", ":k", ":a/b",
                               '#uuid "00000000-0000-0000-0000-0000000000ff"']]); see(11)
tx(add(12, ":m", r'"q\"uote \\ back\nline\ttab"'), add(12, '#hosi/kw "https://x.test/ns#p"', '"iri"'),
   add(12, ":m", '#hosi/kw "https://x.test/a b"')); see(12)
find('#hosi/kw "https://x.test/ns#p"', '"iri"', '"none"')
# a lookup that several entities answer, and one with a value of another kind
tx(add(22, ":s", '"dup"'), add(21, ":s", '"dup"'), add(23, ":s", '"dupe"')); find(":s", '"dup"', '"du"', '"dupe"', "1")
# unique: refused, and nothing of that transaction stays
tx(add(30, ":u", '"only"'), add(31, ":i", '"me"'))
tx(add(32, ":s", '"gone"'), add(32, ":u", '"only"')); see(30, 32); find(":s", '"gone"')
tx(add(32, ":i", '"me"')); see(31, 32)
tx(add(30, ":u", '"only"')); see(30)                                  # the holder itself may say it again
tx(add(33, ":u", '"two"'), add(34, ":u", '"two"')); see(33, 34)       # two in one transaction
tx(add(30, ":u", '"moved"')); tx(add(35, ":u", '"only"')); see(30, 35)  # freed by a replacement
# composite tuples follow their parts
tx(add(40, ":one", "1")); see(40)
tx(add(40, ":r", "10")); see(40)
tx(add(41, ":one", "1"), add(41, ":r", "10")); see(41)                # the same tuple twice: refused
tx(cut(40, ":one", "1")); see(40)
tx(cut(40, ":r", "10")); see(40)
# ranges
tx(add(50, ":s", '"a"'), add(51, ":one", "2"), add(51, ":r", "50"), add(52, ":s", '"b"'), add(53, ":s", '"c"'))
op(1, "{:op :retract-ranges :ranges [[50 52] [900 901]] :extra [:db/add 1 :mark 1]}"); see(1, 50, 51, 52, 53)
op(1, "{:op :retract-ranges :ranges [[50 52]] :extra nil}")
op(1, "{:op :entity :e 53}")
# open again: the data and the schema are kept, and a schema given now is laid over it
close(1)
open_(2, 1, "{:late {:db/cardinality :db.cardinality/many}}")
see(10, 11, 30, 53, h=2)
tx(add(60, ":late", "1"), add(60, ":late", "2"), add(61, ":u", '"moved"'), h=2); see(60, 61, h=2)
close(2)

# ---------------------------------------------------------------- queries and highest-in
def lit(s): return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'
def ask(q, *ins, h=3): op(h, "{:op :query-many :qs [[%s [%s]]]}" % (lit(q), " ".join(ins)))
def top(keys, n, cur="nil"): op(3, "{:op :highest-in :a :by+at :keys [%s] :cur %s :n %s}" % (keys, cur, n))

open_(3, 0, """{:by {:db/valueType :db.type/ref} :at {:db/valueType :db.type/long} :by+at {:db/tupleAttrs [:by :at]}
 :tag {:db/cardinality :db.cardinality/many} :iri {:db/unique :db.unique/value}}""", path="/edge/q")
tx(*[add(e, a, v) for e, a, v in [
    (1, ":type", ":person"), (2, ":type", ":person"), (3, ":type", ":person"),
    (10, ":type", ":note"), (10, ":by", "1"), (10, ":at", "100"), (10, ":iri", '"a"'),
    (11, ":type", ":note"), (11, ":by", "1"), (11, ":at", "200"), (11, ":hidden", "true"),
    (12, ":type", ":note"), (12, ":by", "2"), (12, ":at", "200"), (12, ":tag", '"x"'), (12, ":tag", '"y"'),
    (13, ":type", ":note"), (13, ":by", "2"), (13, ":at", "50"), (13, ":reply", "10"),
    (14, ":type", ":note"), (14, ":by", "3"),                       # no :at: a half-made tuple
    (15, ":type", ":note"), (15, ":at", "-5"),                      # no :by
    (16, ":type", ":note"), (16, ":by", "1"), (16, ":at", '-7'),
    (20, ":mix", "1"), (21, ":mix", '"1"'), (22, ":mix", ":one"), (23, ":mix", "true"), (24, ":mix", "-3")]], h=3)
N = "[?e :type :note]"
ask("[:find ?e :where [?e :type :note]]")
ask("[:find ?e :where (not [?e :hidden _]) [?e :type :note]]")                      # not written first
ask("[:find ?e :where %s (not [?e :tag ?t])]" % N)                                  # ?t is its own inside
ask("[:find ?e :where %s [?e :by ?p] (not [?o :reply ?e])]" % N)
ask("[:find ?e ?v :where [?e :reply ?v] (not-join [?e] [?e :by ?v])]")              # ?v inside is another ?v
ask("[:find ?e :where %s (not [?e :by ?p] [(= ?p 1)])]" % N)
ask("[:find ?e :where %s (or-join [?e] [?e :hidden true] (and [?e :at ?t] [(< ?t 60)]))]" % N)
ask("[:find ?e ?l :in $ ?l :where %s (or-join [?e ?l] (and (not [?e :at _])) (and [?e :at ?t] [(< ?t ?l)]))]" % N, "100")
ask("[:find ?e ?f :where (or-join [?e ?f] (and [?e :reply ?f]) (and [?f :reply ?e]))]")   # the or binds
ask("[:find ?e :in $ [?p ...] :where [?e :by ?p]]", "[1 1 3]")
ask("[:find ?e :in $ [?p ...] :where [?e :by ?p]]", "[]")
ask("[:find ?e ?p :in $ ?t [?p ...] :where [?e :type ?t] [?e :by ?p]]", ":note", "[2 9]")
ask("[:find ?e :in $ ?v :where [?e :iri ?v]]", '"a"')
ask("[:find ?t :where [10 :at ?t]]")
ask("[:find ?e :where [?e :tag] [?e :by 2]]")
ask("[:find ?e :where [?e :at ?t] [?e :by ?p] [(!= ?p 1)]]") if False else None
ask("[:find ?a ?b :where [?a :by ?p] [?b :by ?p] [(< ?a ?b)]]")
ask("[:find ?e :where [?e :reply ?e]]")
ask("[:find ?e :where %s [(= 0 1)]]" % N)
for cmp in ["<", ">", "<=", ">=", "=", "not="]:
    for c in ["1", '"1"', ":one", "true", "nil"]:
        ask("[:find ?e :in $ ?c :where [?e :mix ?v] [(%s ?v ?c)]]" % cmp, c)
for d in ["asc", "desc"]:
    for window in ["", " :limit 2", " :limit 2 :offset 1", " :limit 9 :offset 40", " :offset 2", " :limit 0"]:
        ask("[:find ?e :where %s :order-by [?e :%s]%s]" % (N, d, window))
ask("[:find ?v :where [?e :mix ?v] :order-by [?v :asc]]")
ask("[:find ?t ?e :where [?e :at ?t] :order-by [?t :desc ?e :asc] :limit 4]")
ask("[:find ?e :where [?e :type :nothing] :order-by [?e :desc] :limit 1]")
# highest-in: ties on the order, a cursor, the same key twice, a half-made tuple, keys with nothing
for n in [1, 2, 3, 20, 0]:
    top("1 2", n)
top("1 1 2 3 9", 20); top("3", 5); top("", 5); top("9", 5)
for cur in ["[200 12]", "[200 11]", "[200 99]", "[100 10]", "[-7 16]", "[-100 1]"]:
    top("1 2 3", 2, cur)
close(3)

# nil binds to nothing, used or not
open_(4, 1, "{}", path="/edge/q")
ask("[:find ?e :in $ ?unused :where [?e :type :note]]", "nil", h=4)
ask("[:find ?e :in $ ?v :where [?e :mix ?v]]", "nil", h=4)
ask("[:find ?e :in $ [?v ...] :where [?e :mix ?v]]", "[1 nil :one]", h=4)
ask("[:find ?e :in $ ?v :where [?e :type :note] :order-by [?e :desc] :limit 3]", "nil", h=4)
close(4)

# order-by with a limit over values of every shape, ties, and rows the other clauses drop
open_(5, 0, "{:k {:db/cardinality :db.cardinality/many}}", path="/edge/o")
tx(*[add(100 + i, ":s", v) for i, v in enumerate(['"a"', '"ab"', r'"a\u0000"', r'"a\u0000b"', '""', '"é"', '"あ"', '"b"', '"a"', '"a"'])], h=5)
tx(*[add(200 + i, ":n", str(v)) for i, v in enumerate([5, -5, 0, 300, -300, 5, 5, 1, 2, 3])],
   *[add(200 + i, ":skip", "true") for i in (0, 3, 5)], add(300, ":k", "2"), add(300, ":k", "9"), add(301, ":k", "5"), h=5)
for d in ["asc", "desc"]:
    for n in [1, 2, 3, 5, 50]:
        ask("[:find ?v ?e :where [?e :s ?v] :order-by [?v :%s ?e :asc] :limit %d]" % (d, n), h=5)
        ask("[:find ?v :where [?e :n ?v] (not [?e :skip _]) :order-by [?v :%s] :limit %d :offset 1]" % (d, n), h=5)
        ask("[:find ?e ?v :where [?e :k ?v] :order-by [?v :%s] :limit %d]" % (d, n), h=5)
close(5)

# ranges: both ends, the value written first, empty ones, a constant in the text, a cursor on the ordered variable
open_(6, 0, "{:at {:db/valueType :db.type/long}}", path="/edge/r")
tx(*[add(e, ":at", str(v)) for e, v in enumerate([-50, -1, 0, 1, 5, 5, 9, 100, 1000], start=1)],
   *[add(e, ":id", str(1000 - e)) for e in range(1, 10)], h=6)
RANGES = [("(< ?t ?a) (< ?b ?t)", "100", "0"), ("(<= ?t ?a) (>= ?t ?b)", "5", "5"), ("(< ?t ?a) (> ?t ?b)", "0", "100"),
          ("(< ?a ?t) (<= ?t ?b)", "-1", "9"), ("(> ?a ?t) (>= ?b ?t)", "5", "0"), ("(= ?t ?a) (<= ?t ?b)", "5", "1000"),
          ("(<= ?a ?t) (< ?t ?b)", '"x"', "nil")]
for preds, a, c in RANGES:
    p = " ".join("[%s]" % x for x in preds.replace(") (", ")|(").split("|"))
    ask("[:find ?e :in $ ?a ?b :where [?e :at ?t] %s]" % p, a, c, h=6)
    for d in ["asc", "desc"]:
        ask("[:find ?i :in $ ?a ?b :where [?e :id ?i] [?e :at ?t] %s :order-by [?i :%s] :limit 3]" % (p, d), a, c, h=6)
for d in ["asc", "desc"]:
    for cmp in ["<", "<=", ">", ">=", "="]:
        ask("[:find ?i :where [?e :id ?i] [(%s ?i 995)] :order-by [?i :%s] :limit 2]" % (cmp, d), h=6)
        ask("[:find ?i :in $ ?c :where [(%s ?c ?i)] [?e :id ?i] :order-by [?i :%s] :limit 2 :offset 1]" % (cmp, d), "995", h=6)
close(6)

# ---------------------------------------------------------------- the rest of the door: pages, the high end, copies
open_(7, 0, """{:n {:db/valueType :db.type/long} :m {:db/cardinality :db.cardinality/many} :k {:db/valueType :db.type/long}
 :t {:db/tupleAttrs [:k :n]}}""", path="/edge/p")
def raw(req, h=7): op(h, req)
raw("{:op :count}"); raw("{:op :datoms}"); raw("{:op :page :lo nil :n 3}"); raw("{:op :highest :a :n :cur nil :n 3}")
tx(add(1, ":n", "5"), *[add(2, ":m", str(v)) for v in range(9)], add(3, ":n", "5"), add(3, ":k", "1"), add(4, ":s", '"z"'),
   add(5, ":n", "-2"), add(6, ":n", "300"), add(6, ":m", '"a"'), add(7, ":n", "5"), h=7)
raw("{:op :count}"); raw("{:op :datoms}")
for n in [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 100]:
    for lo in ["nil", "1", "2", "3", "6", "7", "8"]:
        raw("{:op :page :lo %s :n %d}" % (lo, n))
for a in [":n", ":m", ":s", ":t", ":none"]:
    for n in [1, 2, 4, 50]:
        raw("{:op :highest :a %s :cur nil :n %d}" % (a, n))
for cur in ["[5 7]", "[5 3]", "[5 4]", "[5 1]", "[5 99]", "[300 6]", "[-2 5]", "[-100 1]", "[1000 0]"]:
    raw("{:op :highest :a :n :cur %s :n 3}" % cur)
raw('{:op :highest :a :m :cur [8 2] :n 3}'); raw('{:op :highest :a :t :cur [[1 5] 3] :n 3}')
for e in ["1", "2", "99", "nil"]:
    raw("{:op :entity-and-count :e %s}" % e)
raw('{:op :query :q "[:find ?e :in $ ?v :where [?e :n ?v]]" :in [5]}')
raw('{:op :query :q "[:find ?e ?v :where [?e :n ?v] :order-by [?v :desc ?e :asc] :limit 3]" :in []}')
# a copy answers as the file it was made from
raw('{:op :copy-to :path "/edge/copy.redb"}'); close(7)
open_(8, 1, "{}", path="/edge/copy.redb")
raw("{:op :count}", h=8); raw("{:op :datoms}", h=8); raw("{:op :page :lo nil :n 4}", h=8)
raw("{:op :highest :a :n :cur nil :n 3}", h=8); find(":n", "5", "300", h=8)
close(8)
# an attribute made unique over values two entities share
open_(9, 1, "{:n {:db/unique :db.unique/value}}", path="/edge/copy.redb")
open_(10, 1, "{:s {:db/unique :db.unique/value}}", path="/edge/copy.redb")
tx(add(8, ":s", '"z"'), h=10); see(8, h=10); close(10)

# ids at both ends of the range of a long
open_(11, 0, "{}", path="/edge/ends")
tx(add(9223372036854775807, ":s", '"top"'), add(1, ":s", '"one"'), h=11)
see(9223372036854775807, h=11); raw("{:op :datoms}", h=11)
for lo in ["nil", "9223372036854775807"]:
    raw("{:op :page :lo %s :n 1}" % lo, h=11)
raw("{:op :retract-ranges :ranges [[2 9223372036854775807]] :extra nil}", h=11); raw("{:op :datoms}", h=11)
close(11)

# ---------------------------------------------------------------- doubles beside longs
open_(12, 0, """{:n {:db/valueType :db.type/double} :m {:db/cardinality :db.cardinality/many} :u {:db/unique :db.unique/value}
 :by {:db/valueType :db.type/long} :t {:db/tupleAttrs [:by :n]} :one {:db/valueType :db.type/double}}""", path="/edge/d")
NUMS = ["0", "0.0", "-0.0", "1", "1.0", "1.5", "0.5", "-2.5", "-2", "100.0", "1.0e22", "1.0e-7", "9007199254740993",
        "9007199254740992.0", "9007199254740992", "9223372036854775807", "9.223372036854775807E18", "-9.3e18",
        '"1"', "true", ":a"]
tx(*[add(100 + i, ":n", v) for i, v in enumerate(NUMS)], *[add(100 + i, ":by", str(i % 2)) for i, v in enumerate(NUMS) if v[0] in "-0123456789"], h=12)
tx(*[add(1, ":m", v) for v in NUMS], h=12)
see(*range(100, 100 + len(NUMS)), h=12); see(1, h=12); find(":n", *NUMS, h=12)
for v in ["1", "1.0", "0", "-0.0", "0.0", "1.5"]:
    ask("[:find ?e :in $ ?v :where [?e :n ?v]]", v, h=12)
    ask("[:find ?e :where [?e :n %s]]" % v, h=12)
for cmp in ["<", ">", "<=", ">=", "=", "not="]:
    for c in ["0", "0.0", "1", "1.0", "1.5", "-2", "9007199254740992.0", "9007199254740993", "1.0e22"]:
        ask("[:find ?e :in $ ?c :where [?e :n ?v] [(%s ?v ?c)]]" % cmp, c, h=12)
for d in ["asc", "desc"]:
    for n in [1, 3, 4, 8, 50]:
        ask("[:find ?v ?e :where [?e :n ?v] :order-by [?v :%s ?e :asc] :limit %d]" % (d, n), h=12)
        ask("[:find ?v ?e :in $ ?c :where [?e :n ?v] [(>= ?c ?v)] :order-by [?v :%s ?e :desc] :limit %d]" % (d, n), "1.0", h=12)
def q7(req): op(12, req)
q7("{:op :datoms}")
for n in [1, 2, 5, 9, 40]:
    q7("{:op :highest :a :n :cur nil :n %d}" % n)
    q7("{:op :highest-in :a :t :keys [0 1] :cur nil :n %d}" % n)
for cur in ["[1.5 105]", "[1 103]", "[1.0 104]", "[0.0 101]", "[-2.5 107]", "[100.0 999]", "[1.0e22 0]"]:
    q7("{:op :highest :a :n :cur %s :n 4}" % cur)
    q7("{:op :highest-in :a :t :keys [0 1] :cur %s :n 4}" % cur)
# the same number as another kind is another value: replaced, and both allowed under unique
tx(add(2, ":one", "1"), h=12); tx(add(2, ":one", "1.0"), h=12); see(2, h=12)
tx(add(3, ":u", "1"), add(4, ":u", "1.0"), h=12); tx(add(5, ":u", "1.0"), h=12); see(3, 4, 5, h=12)
tx(cut(1, ":m", "1.0"), cut(1, ":m", "-0.0"), h=12); see(1, h=12)
close(12)

# ---------------------------------------------------------------- counts and pulls
open_(13, 0, """{:friend {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
 :part {:db/valueType :db.type/ref :db/isComponent true :db/cardinality :db.cardinality/many}
 :boss {:db/valueType :db.type/ref} :tag {:db/cardinality :db.cardinality/many} :uid {:db/unique :db.unique/identity}}""",
      path="/edge/c")
tx(*[add(e, a, v) for e, a, v in [
    (1, ":name", '"a"'), (1, ":age", "30"), (1, ":friend", "2"), (1, ":friend", "3"), (1, ":tag", '"x"'), (1, ":tag", '"y"'), (1, ":tag", '"z"'),
    (2, ":name", '"b"'), (2, ":age", "30"), (2, ":friend", "1"), (2, ":boss", "1"), (2, ":friend", "4"),
    (3, ":name", '"c"'), (3, ":age", "7"), (3, ":boss", "1"), (3, ":part", "5"), (3, ":friend", "3"),
    (4, ":name", '"d"'), (4, ":friend", "99"), (4, ":boss", "2"), (5, ":label", '"part"'), (5, ":boss", "4"),
    (6, ":name", '"a"'), (6, ":age", "30"), (6, ":uid", '"six"')]], h=13)
def c(q, *ins): ask(q, *ins, h=13)
N = "[?e :name ?n]"
c("[:find (count ?e) :where [?e :name]]"); c("[:find (count ?e) :where [?e :none]]")
c("[:find (count ?n) :where %s]" % N); c("[:find (count ?n) :with ?e :where %s]" % N)
c("[:find (count-distinct ?n) :with ?e :where %s]" % N)
c("[:find ?n (count ?e) :where %s]" % N); c("[:find (count ?e) ?a :where [?e :age ?a]]")
c("[:find ?e (count ?t) :where [?e :tag ?t]]"); c("[:find (count ?t) (count ?e) :where [?e :tag ?t]]")
c("[:find (count-distinct ?e) (count-distinct ?t) :where [?e :tag ?t]]"); c("[:find (count ?e) (count ?e) :where [?e :age]]")
c("[:find ?n :with ?e :where %s]" % N); c("[:find ?a :where [?e :age ?a]]")
for d in ["asc", "desc"]:
    c("[:find ?a (count ?e) :where [?e :age ?a] :order-by [?a :%s]]" % d)
    c("[:find (count ?e) ?n :where %s :order-by [?n :%s] :limit 2 :offset 1]" % (N, d))
    c("[:find ?n :with ?e :where %s :order-by [?n :%s] :limit 3]" % (N, d))
    for n in [1, 3, 20]:
        c("[:find ?n (pull ?e [:name :age]) :where %s :order-by [?n :%s] :limit %d]" % (N, d, n))
PATTERNS = ["[:name]", "[*]", "[:db/id]", "[:db/id :name]", "[:none]", "[:name :none]", "[:friend]", "[:tag]", "[:part]",
            "[{:friend [:name]}]", "[{:friend [:none]}]", "[{:boss [:name {:boss [*]}]}]", "[{:friend ...} :name]",
            "[{:friend 0} :name]", "[{:friend 1} :name]", "[{:friend 2} :name]", "[{:boss ...} :db/id]",
            "[:name {:_boss [:name]}]", "[:_friend]", "[:_part]", "[{:_part [:name]}]", "[* {:friend [:name]}]", "[* :_boss]",
            "[[:tag :limit 2]]", "[(limit :tag 1) :name]", "[[:tag :limit nil]]", "[[:none :default 0] :name]",
            "[(default :age 99)]", "[[:name :as \"N\"] [:age :as :years]]", "[[:friend :limit 1 :as \"f\"]]", "[\"*\"]"]
for p in PATTERNS:
    c("[:find (pull ?e %s) :where [?e :name]]" % p)
    c("[:find ?e (pull ?e %s) :in $ [?e ...] :where]" % p, "[1 3 4 5 77]")
c("[:find (pull ?e [:name]) ?a :where [?e :age ?a]]"); c("[:find (pull ?e [:age]) :where [?e :name]]")
c("[:find (pull ?e [:age]) :with ?e :where [?e :name]]"); c("[:find (pull ?e [:name]) (count ?t) :where [?e :tag ?t]]")
c("[:find ?e (pull ?f [:name]) :where [?e :friend ?f]]")
c("[:find (pull ?v [:name]) :where [?e :tag ?v]]")
close(13)

# ---------------------------------------------------------------- sum, avg, min, max (doubles in halves: the order of adding is free)
open_(14, 0, "{:tag {:db/cardinality :db.cardinality/many}}", path="/edge/g")
tx(*[add(e, a, v) for e, a, v in [
    (1, ":g", '"a"'), (1, ":n", "5"), (2, ":g", '"a"'), (2, ":n", "5"), (3, ":g", '"a"'), (3, ":n", "-2"),
    (4, ":g", '"b"'), (4, ":n", "1.5"), (5, ":g", '"b"'), (5, ":n", "2"), (6, ":g", '"c"'), (6, ":n", "-0.0"),
    (7, ":g", '"d"'), (7, ":n", "9223372036854775807"), (8, ":g", '"d"'), (8, ":n", "-1"),
    (1, ":s", '"x"'), (2, ":s", '"y"'), (3, ":s", '"B"'), (4, ":s", '"ab"'), (1, ":tag", "1"), (1, ":tag", '"z"'), (1, ":tag", ":k")]], h=14)
def g(q, *ins): ask(q, *ins, h=14)
for f in ["sum", "avg", "min", "max"]:
    g("[:find (%s ?n) :in $ [?g ...] :where [?e :g ?g] [?e :n ?n]]" % f, '["a" "b"]')
    g("[:find (%s ?n) :with ?e :in $ [?g ...] :where [?e :g ?g] [?e :n ?n]]" % f, '["a" "b"]')
    g("[:find ?g (%s ?n) :with ?e :where [?e :g ?g] [?e :n ?n]]" % f)
    g("[:find (%s ?n) ?g (count ?e) :where [?e :g ?g] [?e :n ?n]]" % f)
    g("[:find ?g (%s ?n) :with ?e :where [?e :g ?g] [?e :n ?n] :order-by [?g :desc] :limit 2 :offset 1]" % f)
    g("[:find (%s ?n) :where [?e :none ?n]]" % f)
g("[:find (min ?s) (max ?s) :where [?e :s ?s]]"); g("[:find (min ?t) (max ?t) :where [?e :tag ?t]]")
g("[:find (sum ?s) :where [?e :s ?s]]"); g("[:find (avg ?t) :where [?e :tag ?t]]")
close(14)

# ---------------------------------------------------------------- the attribute as a variable
open_(15, 0, """{:m {:db/cardinality :db.cardinality/many} :at {:db/valueType :db.type/long}}""", path="/edge/v")
tx(add(1, ":s", '"x"'), add(1, ":m", "1"), add(1, ":m", "2"), add(2, ":at", "1"), add(2, ":s", '"x"'), add(3, ":m", ":s"), h=15)
def v(q, *ins): ask(q, *ins, h=15)
v("[:find ?e ?a ?v :where [?e ?a ?v]]")
v("[:find ?a ?v :where [1 ?a ?v]]"); v("[:find ?a :where [99 ?a _]]"); v("[:find ?e ?a :where [?e ?a 1]]")
v("[:find ?e ?a ?v :in $ ?a :where [?e ?a ?v]]", ":s"); v("[:find ?e ?v :in $ ?v :where [?e ?a ?v]]", '"x"')
v("[:find ?e ?a :where [?e ?a]]"); v("[:find ?e ?f :where [?e :m ?a] [?f ?a _]]")
v("[:find ?a (count ?e) :where [?e ?a _]]"); v("[:find ?e :where [?e :at _] (not [?e ?a 1])]")
close(15)
