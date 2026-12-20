//! Requests that must be refused, or end, rather than run on or leave the file wrong.

use rust_khana::edn::{self, Value};
use rust_khana::store::Store;

struct File(std::path::PathBuf);

impl File {
    fn new(name: &str) -> File {
        let path = std::env::temp_dir().join(format!("khana-rs-{name}-{}.redb", std::process::id()));
        let _ = std::fs::remove_file(&path);
        File(path)
    }
    fn open(&self, schema: &str) -> Store {
        Store::open(self.0.to_str().unwrap(), schema, "long").unwrap()
    }
}

impl Drop for File {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn op(store: &Store, request: &str) -> String {
    rust_khana::answer(edn::read(request).and_then(|r: Value| rust_khana::op(store, &r)))
}

#[test]
fn a_bracket_that_closes_nothing_is_an_error() {
    for text in [")", "]", "}", "[)", "(]", "{:a ]", "[1 [2 }]]", "#uuid )"] {
        assert!(edn::read(text).is_err(), "{text}");
    }
    assert!(edn::read("[() [] {}]").is_ok());
}

#[test]
fn a_component_that_is_its_own_part_is_pulled_once() {
    let file = File::new("component");
    let store = file.open("{:part {:db/valueType :db.type/ref :db/isComponent true}}");
    let tx = "{:op :transact :ops [[:db/add 10 :part 10] [:db/add 20 :part 21] [:db/add 21 :part 20]]}";
    assert_eq!(op(&store, tx), "[:ok nil]");
    let pull_rows = |e: i64| op(&store, &format!("{{:op :query :q \"[:find (pull ?e [*]) :in $ ?e :where]\" :in [{e}]}}"));
    assert!(pull_rows(10).starts_with("[:ok"), "{}", pull_rows(10));
    assert!(pull_rows(20).starts_with("[:ok"), "{}", pull_rows(20));
}

#[test]
fn an_attribute_with_a_nul_is_refused() {
    let file = File::new("nul");
    let store = file.open("{}");
    let answer = op(&store, "{:op :transact :ops [[:db/add 1 #hosi/kw \"a\u{0}b\" 1]]}");
    assert!(answer.starts_with("[:error"), "{answer}");
    assert_eq!(op(&store, "{:op :count}"), "[:ok 0]");
}

#[test]
fn an_earlier_opening_writes_under_the_widened_schema() {
    let file = File::new("widen");
    let store = file.open("{}");
    // as a second handle on the same file does
    store.widen("{:u {:db/unique :db.unique/value}}", "long").unwrap();
    assert_eq!(op(&store, "{:op :transact :ops [[:db/add 1 :u \"x\"]]}"), "[:ok nil]");
    let answer = op(&store, "{:op :transact :ops [[:db/add 2 :u \"x\"]]}");
    assert!(answer.contains("unique constraint"), "{answer}");
}
