//! The rank planner changes the order of the clauses, never the answer. Its own file: the planner is picked by a
//! variable of the whole process.
#![cfg(feature = "sara-plan")]

use rust_khana::edn::{self, Value};
use rust_khana::store::Store;

#[test]
fn a_query_ordered_by_rank_answers_as_the_planner_does() {
    let path = std::env::temp_dir().join(format!("khana-rs-rank-{}.redb", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let store = Store::open(path.to_str().unwrap(), "{:next {:db/valueType :db.type/ref}}", "long").unwrap();
    let op = |r: &str| rust_khana::answer(edn::read(r).and_then(|r| rust_khana::op(&store, &r)));
    let adds: Vec<String> = (1..=300)
        .map(|e| {
            let hidden = if e % 7 == 0 { format!("[:db/add {e} :hidden true]") } else { String::new() };
            format!("[:db/add {e} :next {}] [:db/add {e} :team {}] {hidden}", e % 300 + 1, e % 3)
        })
        .collect();
    assert_eq!(op(&format!("{{:op :transact :ops [{}]}}", adds.join(" "))), "[:ok nil]");
    let ask = |q: &str| {
        let text = edn::write(&Value::Str(q.into()));
        op(&format!("{{:op :query-many :qs [[{text} [1]]]}}"))
    };
    // ten clauses in a chain (more than `best` tries), a `not`, an `or`, and a product (left to greedy)
    let chain: String = (0..9).map(|i| format!("[?e{i} :next ?e{}] ", i + 1)).collect();
    let queries = [
        format!("[:find ?e0 ?e9 :in $ ?t :where {chain} [?e9 :team ?t]]"),
        "[:find ?e :in $ ?t :where (not [?e :hidden _]) [?e :team ?t]]".into(),
        "[:find ?e :in $ ?t :where [?e :next ?n] (or-join [?e ?t] [?e :team ?t] [?e :hidden true]) [?n :team ?t]]".into(),
        "[:find ?a ?b :in $ ?t :where [?a :hidden true] [?b :hidden true] [?a :team ?t] [?b :team ?t]]".into(),
    ];
    std::env::set_var("RUST_KHANA_PLAN", "rust");
    let expected: Vec<String> = queries.iter().map(|q| ask(q)).collect();
    std::env::set_var("RUST_KHANA_PLAN", "rank");
    for (q, want) in queries.iter().zip(&expected) {
        assert!(want.starts_with("[:ok"), "{want}: {q}");
        assert_eq!(&ask(q), want, "{q}");
    }
    let _ = std::fs::remove_file(&path);
}
