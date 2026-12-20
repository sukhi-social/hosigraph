//! Learning changes the order of the clauses, never the answer.
#![cfg(feature = "sara-plan")]

use rust_khana::edn::{self, Value};
use rust_khana::store::Store;

#[test]
fn a_query_that_is_learning_answers_as_the_planner_does() {
    let path = std::env::temp_dir().join(format!("khana-rs-learn-{}.redb", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let store = Store::open(path.to_str().unwrap(), "{:n {:db/valueType :db.type/long}}", "long").unwrap();
    let op = |r: &str| rust_khana::answer(edn::read(r).and_then(|r| rust_khana::op(&store, &r)));
    let adds: Vec<String> = (1..=300)
        .map(|e| {
            let hidden = if e % 7 == 0 { format!("[:db/add {e} :hidden true]") } else { String::new() };
            format!("[:db/add {e} :n {e}] [:db/add {e} :team {}] {hidden}", e % 3)
        })
        .collect();
    assert_eq!(op(&format!("{{:op :transact :ops [{}]}}", adds.join(" "))), "[:ok nil]");
    let ask = |q: &str, input: &str| {
        let text = edn::write(&Value::Str(q.into()));
        op(&format!("{{:op :query-many :qs [[{text} [{input}]]]}}"))
    };
    let queries = [
        ("[:find ?e :in $ ?t :where (not [?e :hidden _]) [?e :team ?t]]", ["0", "1"]),
        ("[:find ?e :in $ ?m :where [?e :n ?n] [(> ?n ?m)] (not-join [?e] [?e :hidden true])]", ["10", "290"]),
        ("[:find ?e :in $ ?t :where [?e :n ?n] (or-join [?e ?t] [?e :team ?t] [?e :hidden true]) :order-by [?e :desc] :limit 5]", ["2", "0"]),
    ];
    let expected: Vec<Vec<String>> = queries.iter().map(|(q, ins)| ins.iter().map(|i| ask(q, i)).collect()).collect();
    std::env::set_var("RUST_KHANA_PLAN", "learn");
    // past the 64th run, where the other planner is tried again
    for run in 0..150 {
        for ((q, ins), want) in queries.iter().zip(&expected) {
            let at = run % 2;
            assert_eq!(ask(q, ins[at]), want[at], "run {run}: {q}");
        }
    }
    // much is written: what was learned is forgotten, and the answers are those of the new data
    for planner in ["learn", "feedback"] {
        let from = if planner == "learn" { 1_000 } else { 3_000 };
        let adds: Vec<String> = (from..from + 1_000)
            .map(|e| format!("[:db/add {e} :n {e}] [:db/add {e} :team {}]", e % 3))
            .collect();
        std::env::set_var("RUST_KHANA_PLAN", "rust");
        assert_eq!(op(&format!("{{:op :transact :ops [{}]}}", adds.join(" "))), "[:ok nil]");
        let expected: Vec<Vec<String>> = queries.iter().map(|(q, ins)| ins.iter().map(|i| ask(q, i)).collect()).collect();
        std::env::set_var("RUST_KHANA_PLAN", planner);
        for run in 0..40 {
            for ((q, ins), want) in queries.iter().zip(&expected) {
                assert_eq!(ask(q, ins[run % 2]), want[run % 2], "{planner}, run {run}: {q}");
            }
        }
    }
    let _ = std::fs::remove_file(&path);
}
