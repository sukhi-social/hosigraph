//! What learning costs and where it ends: for each query, the time of the first 60 runs together, then of a run
//! after them (the mean of 40).  usage: cargo run --release --features sara-plan,leapfrog --example learn_bench

use rust_khana::edn;
use rust_khana::store::Store;
use std::time::Instant;

fn main() {
    let path = std::env::temp_dir().join(format!("khana-rs-learnbench-{}.redb", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let schema = "{:user/name {:db/unique :db.unique/value} :user/team {} :post/author {:db/valueType :db.type/ref}
                   :post/tag {:db/cardinality :db.cardinality/many} :post/at {:db/valueType :db.type/long}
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
    // one author with very many posts, ten of them "mine"
    for p in 0..20_000u64 {
        let e = 100_000 + p;
        adds.push(format!("[:db/add {e} :post/author 3000]"));
        if p % 2_000 == 0 {
            adds.push(format!("[:db/add {e} :post/tag \"mine\"]"));
        }
    }
    for u in 3_001..=3_010u64 {
        adds.push(format!("[:db/add {u} :user/team 9]"));
        for f in [1, 2, 3] {
            adds.push(format!("[:db/add {u} :user/follows {f}]"));
        }
    }
    for p in 0..20_000u64 {
        let e = 200_000 + p;
        adds.push(format!("[:db/add {e} :post/author {}]", 3_001 + p % 10));
        if p % 4_000 == 0 {
            adds.push(format!("[:db/add {e} :post/tag \"fifty\"]"));
        }
    }
    for chunk in adds.chunks(2_000) {
        assert_eq!(op(&format!("{{:op :transact :ops [{}]}}", chunk.join(" "))), "[:ok nil]");
    }

    // (label, query, the inputs, taken in turn)
    let queries: &[(&str, &str, &[&str])] = &[
        ("triangles", "[:find ?a ?b ?c :where [?a :user/follows ?b] [?b :user/follows ?c] [?c :user/follows ?a]]", &[""]),
        ("heavy and light inputs", "[:find ?p :in $ ?u ?t :where [?p :post/author ?u] [?p :post/tag ?t]]", &["3000 \"mine\"", "41 \"even\""]),
        ("two tags", "[:find ?p ?q :where [?p :post/tag \"mine\"] [?p :post/author ?u] [?q :post/author ?u] [?q :post/tag \"mine\"]]", &[""]),
        ("busy users, a tag", "[:find ?p :where [?u :user/team 9] [?p :post/author ?u] [?p :post/tag \"fifty\"]]", &[""]),
        ("nine clauses", "[:find ?p ?q :where [?u :user/team 9] [?u :user/follows ?f] [?f :user/name ?n] [?f :user/team ?t] [?p :post/author ?u] [?p :post/tag \"fifty\"] [?p :post/at ?at] [?q :post/author ?f] [?q :post/tag \"rare\"]]", &[""]),
        ("limit that finds none", "[:find ?p ?at :where [?p :post/at ?at] [?p :post/author ?u] [?u :user/team ?m] [(> ?m 100)] :order-by [?at :desc] :limit 5]", &[""]),
    ];
    let only = std::env::var("BENCH_PLANNERS").unwrap_or("greedy,learn".into());
    for (label, q, inputs) in queries {
        let text = edn::write(&edn::Value::Str((*q).into()));
        let requests: Vec<String> = inputs.iter().map(|i| format!("{{:op :query-many :qs [[{text} [{i}]]]}}")).collect();
        std::env::set_var("RUST_KHANA_PLAN", "rust");
        let want: Vec<String> = requests.iter().map(|r| op(r)).collect();
        for planner in only.split(',') {
            std::env::set_var("RUST_KHANA_PLAN", planner);
            // the text differs by planner, so that none starts with what another learned
            let requests: Vec<String> = requests.iter().map(|r| r.replace(":where", &format!(":where{}", " ".repeat(planner.len())))).collect();
            let run = |i: usize| assert_eq!(op(&requests[i % requests.len()]), want[i % want.len()], "{label}: {planner}");
            let began = Instant::now();
            let mut warm = 0;
            while warm < std::env::var("BENCH_WARM").ok().and_then(|v| v.parse().ok()).unwrap_or(60) && began.elapsed().as_secs() < 8 {
                run(warm);
                warm += 1;
            }
            let first = began.elapsed().as_secs_f64() * 1000.0;
            let began = Instant::now();
            let mut after = 0;
            while after < 40 && began.elapsed().as_secs() < 4 {
                run(after);
                after += 1;
            }
            let each = began.elapsed().as_secs_f64() * 1000.0 / after as f64;
            println!("{label:<24}|{planner:<8}|{first:>9.1}|{warm:>3}|{each:>9.3}");
        }
    }
    let _ = std::fs::remove_file(&path);
}
