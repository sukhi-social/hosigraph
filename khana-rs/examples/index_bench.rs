//! What the indexes cost: reads and the best time of a few runs, for queries and for writing.
//! usage: cargo run --release --features sara-plan --example index_bench

use rust_khana::edn;
use rust_khana::store::Store;
use std::time::Instant;

fn main() {
    let path = std::env::temp_dir().join(format!("khana-rs-index-{}.redb", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let schema = "{:user/name {:db/unique :db.unique/value} :user/team {} :post/author {:db/valueType :db.type/ref}
                   :post/tag {:db/cardinality :db.cardinality/many} :post/at {:db/valueType :db.type/long}
                   :user/seen {:db/cardinality :db.cardinality/many :db/valueType :db.type/long}
                   :user/follows {:db/cardinality :db.cardinality/many :db/valueType :db.type/ref}}";
    let store = Store::open(path.to_str().unwrap(), schema, "long").unwrap();
    let op = |r: &str| rust_khana::answer(edn::read(r).and_then(|r| rust_khana::op(&store, &r)));
    let mut adds = Vec::new();
    for u in 1..=2_000u64 {
        adds.push(format!("[:db/add {u} :user/name \"u{u}\"] [:db/add {u} :user/team {}]", u % 4));
        for i in 1..=20u64 {
            adds.push(format!("[:db/add {u} :user/follows {}]", 1 + (u * 31 + i * i * 97) % 2_000));
        }
    }
    for p in 0..40_000u64 {
        let (e, author) = (10_000 + p, 1 + (p * 7919) % 2_000);
        let tag = if p % 1_000 == 0 { "rare" } else if p % 2 == 0 { "even" } else { "odd" };
        adds.push(format!("[:db/add {e} :post/author {author}] [:db/add {e} :post/tag \"{tag}\"] [:db/add {e} :post/at {p}]"));
    }
    // a few users who have seen a great many things
    for u in 1..=20u64 {
        for t in 0..1_000u64 {
            adds.push(format!("[:db/add {u} :user/seen {t}]"));
        }
    }
    let began = Instant::now();
    for chunk in adds.chunks(2_000) {
        assert_eq!(op(&format!("{{:op :transact :ops [{}]}}", chunk.join(" "))), "[:ok nil]");
    }
    let bulk = began.elapsed().as_secs_f64() * 1000.0;
    let began = Instant::now();
    for i in 0..3_000u64 {
        let e = 900_000 + i;
        op(&format!("{{:op :transact :ops [[:db/add {e} :post/author 1] [:db/add {e} :post/at {i}]]}}"));
    }
    println!("write: bulk {bulk:.0} ms, 3000 small {:.0} ms", began.elapsed().as_secs_f64() * 1000.0);

    let queries = [
        ("triangles", "[:find ?a ?b ?c :where [?a :user/follows ?b] [?b :user/follows ?c] [?c :user/follows ?a]]"),
        ("range of one entity", "[:find ?u ?t :where [?u :user/team 1] [?u :user/seen ?t] [(> ?t 990)]]"),
        ("range, entity known", "[:find ?t :where [?u :user/name \"u1\"] [?u :user/seen ?t] [(> ?t 990)]]"),
        ("scan of longs", "[:find ?p :where [?p :post/at ?t] [(= ?t ?p)]]"),
        ("scan of strings", "[:find ?p :where [?p :post/tag ?t] [(= ?t ?p)]]"),
        ("long scan", "[:find (count ?p) :where [?p :post/at ?t] [(>= ?t 0)]]"),
        ("small join", "[:find ?p :where [?u :user/name \"u41\"] [?p :post/author ?u] [?p :post/tag \"even\"]]"),
        ("two tags", "[:find ?p ?q :where [?p :post/tag \"rare\"] [?p :post/author ?u] [?q :post/author ?u] [?q :post/tag \"rare\"]]"),
        ("late posts of a team", "[:find ?p :where [?u :user/team 3] [?p :post/author ?u] [?p :post/at ?t] [(> ?t 39900)]]"),
    ];
    for (label, q) in queries {
        let text = edn::write(&edn::Value::Str(q.into()));
        let request = format!("{{:op :query-many :qs [[{text} []]]}}");
        let mut first = None;
        let only = std::env::var("BENCH_PLANNERS").unwrap_or("greedy,rank,best".into());
        for planner in only.split(',') {
            std::env::set_var("RUST_KHANA_PLAN", planner);
            let mut ms = f64::MAX;
            let mut answer = String::new();
            let before = rust_khana::visited();
            let mut runs = 0;
            let began = Instant::now();
            while runs < 30 && (runs < 3 || began.elapsed().as_secs_f64() < 1.0) {
                let start = Instant::now();
                answer = op(&request);
                ms = ms.min(start.elapsed().as_secs_f64() * 1000.0);
                runs += 1;
            }
            assert!(answer.starts_with("[:ok"), "{answer}");
            assert_eq!(first.get_or_insert_with(|| answer.clone()), &answer, "{label}: {planner}");
            println!("{label:<22} {planner:>6} {:>10} {ms:>9.3}", (rust_khana::visited() - before) / runs);
        }
    }
    let _ = std::fs::remove_file(&path);
}
