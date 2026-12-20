//! The tree search tries orders, gives some up half way, and never changes the answer.  Its own file: the planner
//! is picked by a variable of the whole process.
#![cfg(feature = "sara-plan")]

use rust_khana::edn::{self, Value};
use rust_khana::store::Store;

#[test]
fn a_query_under_tree_search_answers_as_the_planner_does() {
    let path = std::env::temp_dir().join(format!("khana-rs-uct-{}.redb", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let store = Store::open(path.to_str().unwrap(), "{:next {:db/valueType :db.type/ref}}", "long").unwrap();
    let op = |r: &str| rust_khana::answer(edn::read(r).and_then(|r| rust_khana::op(&store, &r)));
    let adds: Vec<String> = (1..=3000)
        .map(|e| {
            let hidden = if e % 7 == 0 { format!("[:db/add {e} :hidden true]") } else { String::new() };
            let rare = if e % 500 == 0 { format!("[:db/add {e} :rare true]") } else { String::new() };
            format!("[:db/add {e} :next {}] [:db/add {e} :team {}] {hidden} {rare}", e % 3000 + 1, e % 3)
        })
        .collect();
    assert_eq!(op(&format!("{{:op :transact :ops [{}]}}", adds.join(" "))), "[:ok nil]");
    let ask = |q: &str, input: &str| {
        let text = edn::write(&Value::Str(q.into()));
        op(&format!("{{:op :query-many :qs [[{text} [{input}]]]}}"))
    };
    let chain: String = (0..5).map(|i| format!("[?e{i} :next ?e{}] ", i + 1)).collect();
    let queries = [
        format!("[:find ?e0 ?e5 :in $ ?t :where {chain} [?e5 :team ?t] [?e0 :rare true]]"),
        "[:find ?e :in $ ?t :where (not [?e :hidden _]) [?e :team ?t] [?e :next ?n] [?n :rare true]]".into(),
        "[:find ?e :in $ ?t :where [?e :next ?n] (or-join [?e ?t] [?e :team ?t] [?e :hidden true]) [?n :team ?t]]".into(),
        "[:find ?a ?b :in $ ?t :where [?a :rare true] [?b :rare true] [?a :team ?t] [?b :team ?t] [(< ?a ?b)]]".into(),
        "[:find ?e :in $ ?t :where [?e :team ?t] [?e :next ?n] [?n :hidden true] :order-by [?e :desc] :limit 5]".into(),
    ];
    std::env::set_var("RUST_KHANA_PLAN", "rust");
    let inputs = ["0", "1", "2"];
    let expected: Vec<Vec<String>> = queries.iter().map(|q| inputs.iter().map(|i| ask(q, i)).collect()).collect();
    std::env::set_var("RUST_KHANA_PLAN", "uct");
    for run in 0..200 {
        for (q, want) in queries.iter().zip(&expected) {
            assert_eq!(ask(q, inputs[run % 3]), want[run % 3], "run {run}: {q}");
        }
    }
    let _ = std::fs::remove_file(&path);
}
