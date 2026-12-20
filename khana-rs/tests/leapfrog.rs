//! Leapfrog Triejoin answers as the nested loops do.  Its own file: the planner is picked by a variable of the
//! whole process.
#![cfg(feature = "leapfrog")]

use rust_khana::edn::{self, Value};
use rust_khana::store::Store;

const SCHEMA: &str = "{:to {:db/cardinality :db.cardinality/many :db/valueType :db.type/ref}
    :tag {:db/cardinality :db.cardinality/many} :name {:db/unique :db.unique/value}}";

/// A fixed stream of numbers that look like none.
fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

#[test]
fn a_join_answers_as_the_nested_loops_do() {
    let path = std::env::temp_dir().join(format!("khana-rs-leapfrog-{}.redb", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let store = Store::open(path.to_str().unwrap(), SCHEMA, "long").unwrap();
    let mut seed = 0x9e37_79b9_7f4a_7c15;
    let op = |store: &Store, r: &str| rust_khana::answer(edn::read(r).and_then(|r| rust_khana::op(store, &r)));
    let mut adds = Vec::new();
    for e in 1..=60u64 {
        adds.push(format!("[:db/add {e} :name \"n{e}\"] [:db/add {e} :team {}]", next(&mut seed) % 4));
        // values of several kinds under one attribute
        adds.push(format!("[:db/add {e} :size {}]", ["1", "1.0", "-3", "2.5", "\"1\"", ":one", "true", "60"][(next(&mut seed) % 8) as usize]));
        for _ in 0..next(&mut seed) % 6 {
            adds.push(format!("[:db/add {e} :to {}]", 1 + next(&mut seed) % 60));
        }
        for _ in 0..next(&mut seed) % 3 {
            adds.push(format!("[:db/add {e} :tag \"t{}\"]", next(&mut seed) % 5));
        }
    }
    assert_eq!(op(&store, &format!("{{:op :transact :ops [{}]}}", adds.join(" "))), "[:ok nil]");
    // some taken back, so that the third index follows retractions
    let gone: Vec<String> = (1..=60).step_by(5).map(|e| format!("[:db/retract {e} :team 0] [:db/retract {e} :tag \"t1\"]")).collect();
    assert_eq!(op(&store, &format!("{{:op :transact :ops [{}]}}", gone.join(" "))), "[:ok nil]");

    let queries: &[(&str, &str)] = &[
        ("[:find ?a ?b ?c :where [?a :to ?b] [?b :to ?c] [?c :to ?a]]", ""),
        ("[:find ?a ?b :where [?a :to ?b] [?b :to ?a] [?a :team 1]]", ""),
        ("[:find ?a ?c :where [?a :to ?b] [?b :to ?c] [?a :tag ?t] [?c :tag ?t] [(not= ?a ?c)]]", ""),
        ("[:find ?a :in $ ?t :where [?a :team ?t] [?a :to _]]", "2"),
        ("[:find ?a ?b :in $ [?a ...] :where [?a :to ?b]]", "[1 2 3 999 \"x\" 2.0]"),
        ("[:find ?a ?n :in $ ?m :where [?m :to ?a] [?a :name ?n]]", "7"),
        ("[:find ?a ?b :where [?a :size ?s] [?b :size ?s] [(< ?a ?b)]]", ""),
        ("[:find ?a ?s :where [?a :size ?s] [?a :team ?s]]", ""),
        ("[:find ?a ?s :where [?a :to ?s] [?b :size ?s]]", ""),
        ("[:find ?t (count ?a) :where [?a :tag ?t] [?a :team 1]]", ""),
        ("[:find ?a :where [_ :to ?a] [?a :tag \"t2\"]]", ""),
        ("[:find ?a :where [1 :name \"n1\"] [?a :team 3]]", ""),
        ("[:find ?a :where [1 :name \"no\"] [?a :team 3]]", ""),
        ("[:find ?a :where [?a :to ?b] [?b :team 9]]", ""),
        ("[:find ?a ?t :where [?a :team ?t] [(> ?t 1)] [(= 1 1)]]", ""),
        ("[:find ?a ?s :where [?a :size ?s] [(> ?s 1)] [(<= ?s 2.5)] [?a :to ?b]]", ""),
        ("[:find ?a ?s :in $ ?m :where [?a :size ?s] [(< ?s ?m)]]", "\"z\""),
    ];
    let ask = |store: &Store, (q, input): &(&str, &str)| {
        let text = edn::write(&Value::Str((*q).into()));
        op(store, &format!("{{:op :query-many :qs [[{text} [{input}]]]}}"))
    };
    std::env::set_var("RUST_KHANA_PLAN", "rust");
    let expected: Vec<String> = queries.iter().map(|q| ask(&store, q)).collect();
    std::env::set_var("RUST_KHANA_PLAN", "leapfrog");
    for (q, want) in queries.iter().zip(&expected) {
        assert!(want.starts_with("[:ok"), "{want}: {}", q.0);
        assert_eq!(&ask(&store, q), want, "{}", q.0);
    }
    // the third index is made again when the file is opened
    drop(store);
    let store = Store::open(path.to_str().unwrap(), SCHEMA, "long").unwrap();
    for (q, want) in queries.iter().zip(&expected) {
        assert_eq!(&ask(&store, q), want, "reopened: {}", q.0);
    }
    let _ = std::fs::remove_file(&path);
}
