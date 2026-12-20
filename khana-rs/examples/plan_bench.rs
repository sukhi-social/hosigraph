//! The same queries under each planner: the answers, the index entries read, and the time.
//! usage: cargo run --release --features sara-plan --example plan_bench

use rust_khana::edn;
use rust_khana::store::Store;
use std::time::Instant;

fn main() {
    let path = std::env::temp_dir().join(format!("khana-rs-plan-{}.redb", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let schema = "{:user/name {:db/unique :db.unique/value} :user/team {} :post/author {:db/valueType :db.type/ref}
                   :post/tag {:db/cardinality :db.cardinality/many} :post/at {:db/valueType :db.type/long} :user/follows {:db/cardinality :db.cardinality/many :db/valueType :db.type/ref}}";
    let store = Store::open(path.to_str().unwrap(), schema, "long").unwrap();
    let op = |r: &str| rust_khana::answer(edn::read(r).and_then(|r| rust_khana::op(&store, &r)));
    let mut adds = Vec::new();
    for u in 1..=2_000 {
        adds.push(format!("[:db/add {u} :user/name \"u{u}\"] [:db/add {u} :user/team {}]", u % 4));
    }
    for p in 0..40_000u64 {
        let e = 10_000 + p;
        let author = 1 + (p * 7919) % 2_000;
        let tag = if p % 1_000 == 0 { "rare" } else if p % 2 == 0 { "even" } else { "odd" };
        adds.push(format!("[:db/add {e} :post/author {author}] [:db/add {e} :post/tag \"{tag}\"] [:db/add {e} :post/at {p}]"));
    }
    // team 9: few members who post a great deal; "fifty": a tag on 50 posts, five of them theirs
    for u in 3_001..=3_010u64 {
        adds.push(format!("[:db/add {u} :user/team 9]"));
    }
    for p in 0..20_000u64 {
        let e = 100_000 + p;
        adds.push(format!("[:db/add {e} :post/author {}]", 3_001 + p % 10));
        if p % 4_000 == 0 {
            adds.push(format!("[:db/add {e} :post/tag \"fifty\"]"));
        }
    }
    for p in 0..45u64 {
        adds.push(format!("[:db/add {} :post/tag \"fifty\"]", 10_001 + p * 2));
    }
    // team 8: ten members with one post each; "hundred": a tag on 100 posts
    for u in 4_001..=4_010u64 {
        adds.push(format!("[:db/add {u} :user/team 8] [:db/add {} :post/author {u}]", 200_000 + u));
    }
    adds.push("[:db/add 204001 :post/tag \"hundred\"]".into());
    for p in 0..99u64 {
        adds.push(format!("[:db/add {} :post/tag \"hundred\"]", 20_001 + p * 2));
    }
    // each of 2000 follows twenty of the others
    for u in 1..=2_000u64 {
        for i in 1..=20u64 {
            adds.push(format!("[:db/add {u} :user/follows {}]", 1 + (u * 31 + i * i * 97) % 2_000));
        }
    }
    for u in 3_001..=3_010u64 {
        for f in [1, 2, 3] {
            adds.push(format!("[:db/add {u} :user/follows {f}]"));
        }
    }
    for chunk in adds.chunks(2_000) {
        assert_eq!(op(&format!("{{:op :transact :ops [{}]}}", chunk.join(" "))), "[:ok nil]");
    }
    let queries = [
        ("team, then rare tag", "[:find ?p :where [?u :user/team 1] [?p :post/author ?u] [?p :post/tag \"rare\"]]"),
        ("even posts of one user", "[:find ?p :where [?p :post/tag \"even\"] [?p :post/author ?u] [?u :user/name \"u41\"]]"),
        ("rare tag, its team", "[:find ?n :where [?u :user/name ?n] [?u :user/team 2] [?p :post/author ?u] [?p :post/tag \"rare\"]]"),
        ("late posts of a team", "[:find ?p :where [?u :user/team 3] [?p :post/author ?u] [?p :post/at ?t] [(> ?t 39900)]]"),
        ("two tags, one author", "[:find ?p ?q :where [?p :post/tag \"rare\"] [?p :post/author ?u] [?q :post/author ?u] [?q :post/tag \"rare\"]]"),
        ("few busy users, a tag", "[:find ?p :where [?u :user/team 9] [?p :post/author ?u] [?p :post/tag \"fifty\"]]"),
        ("few quiet users, a tag", "[:find ?p :where [?u :user/team 8] [?p :post/author ?u] [?p :post/tag \"hundred\"]]"),
        ("nine clauses", "[:find ?p ?q :where [?u :user/team 9] [?u :user/follows ?f] [?f :user/name ?n] [?f :user/team ?t] [?p :post/author ?u] [?p :post/tag \"fifty\"] [?p :post/at ?at] [?q :post/author ?f] [?q :post/tag \"rare\"]]"),
        ("follow triangles", "[:find ?a ?b ?c :where [?a :user/follows ?b] [?b :user/follows ?c] [?c :user/follows ?a]]"),
    ];
    println!("{:<24} {:>8} {:>10} {:>9}", "query", "planner", "read", "ms");
    for (label, q) in queries {
        let request = format!("{{:op :query-many :qs [[{} []]]}}", edn::write(&edn::Value::Str(q.into())));
        let mut first = None;
        // without the feature `leapfrog` that name is just greedy
        let planners = ["rust", "greedy", "best", "rank", "learn", "uct", "leapfrog"];
        // BENCH_PLANNERS=rank,best runs only those
        let only = std::env::var("BENCH_PLANNERS").ok();
        let take = if cfg!(feature = "leapfrog") { 7 } else { 6 };
        for planner in planners.into_iter().take(take).filter(|p| only.as_ref().is_none_or(|o| o.split(',').any(|x| x == *p))) {
            std::env::set_var("RUST_KHANA_PLAN", planner);
            if planner == "learn" || planner == "uct" {
                // the first runs, in which it is still trying
                let before = rust_khana::visited();
                let began = Instant::now();
                let mut tried = 0;
                // fewer for a query too slow to try that often
                while tried < if planner == "uct" { 200 } else { 20 } && began.elapsed().as_secs() < 20 {
                    op(&request);
                    tried += 1;
                }
                println!("{label:<24} {:>8} {:>10} in {tried} runs", "trials", rust_khana::visited() - before);
            }
            let (before, start) = (rust_khana::visited(), Instant::now());
            let mut answer = String::new();
            for _ in 0..5 {
                answer = op(&request);
            }
            let ms = start.elapsed().as_secs_f64() * 1000.0 / 5.0;
            assert!(answer.starts_with("[:ok"), "{answer}");
            assert_eq!(first.get_or_insert_with(|| answer.clone()), &answer, "{label}: {planner} answers otherwise");
            println!("{label:<24} {planner:>8} {:>10} {ms:>9.2}", (rust_khana::visited() - before) / 5);
        }
    }
    let _ = std::fs::remove_file(&path);
}
