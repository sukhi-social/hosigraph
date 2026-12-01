// The workload of ../kv_eval.c, for redb.
//
//   redb-eval bench DIR MODE    MODE: immediate | none  (Durability)
//   redb-eval build DIR         a durable bulk load, for the corruption test
//   redb-eval scan  DIR         read every key in order; say what happened
//   redb-eval check DIR         Database::check_integrity, then scan
//
// The data file is DIR/db.redb.
use redb::{Database, Durability, ReadableDatabase, ReadableTable, TableDefinition};
use std::time::Instant;

const T: TableDefinition<&[u8], ()> = TableDefinition::new("ave");
const BULK: u64 = 1_000_000;
const SMALL: usize = 2000;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn key(a: u32, v: u64, e: u64) -> [u8; 20] {
    let mut k = [0u8; 20];
    k[..4].copy_from_slice(&a.to_be_bytes());
    k[4..12].copy_from_slice(&v.to_be_bytes());
    k[12..].copy_from_slice(&e.to_be_bytes());
    k
}

fn bulk(db: &Database, rng: &mut Rng) {
    for b in 0..BULK / 10_000 {
        let tx = db.begin_write().unwrap();
        {
            let mut t = tx.open_table(T).unwrap();
            for i in 0..10_000 {
                let k = key(1 + (rng.next() % 8) as u32, rng.next() % 1_000_000_000_000, b * 10_000 + i);
                t.insert(&k[..], ()).unwrap();
            }
        }
        tx.commit().unwrap();
    }
}

fn newest20(db: &Database, a: u32, below: u64) -> usize {
    let tx = db.begin_read().unwrap();
    let t = tx.open_table(T).unwrap();
    let lo = key(a, 0, 0);
    let hi = key(a, below, u64::MAX);
    t.range(&lo[..]..=&hi[..]).unwrap().rev().take(20).count()
}

fn scan(db: &Database) -> String {
    let tx = match db.begin_read() { Ok(t) => t, Err(e) => return format!("stopped: {e}") };
    let t = match tx.open_table(T) { Ok(t) => t, Err(e) => return format!("stopped: {e}") };
    let iter = match t.iter() { Ok(i) => i, Err(e) => return format!("stopped: {e}") };
    let (mut n, mut disorder, mut digest) = (0u64, 0u64, 1469598103934665603u64);
    let mut prev: Vec<u8> = Vec::new();
    for item in iter {
        match item {
            Ok((k, _)) => {
                let k = k.value();
                if k.len() != 20 || (n > 0 && prev.as_slice() >= k) { disorder += 1; }
                for b in k { digest ^= *b as u64; digest = digest.wrapping_mul(1099511628211); }
                prev = k.to_vec();
                n += 1;
            }
            Err(e) => return format!("redb: {n} keys; stopped: {e}"),
        }
    }
    format!("redb: {n} keys, {disorder} out of order or misshapen; stopped: read to the end; digest {digest:016x}")
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (cmd, dir) = (args[1].as_str(), args[2].as_str());
    std::fs::create_dir_all(dir).unwrap();
    let path = format!("{dir}/db.redb");
    let mut rng = Rng(88172645463325252);
    match cmd {
        "bench" => {
            let durability = if args.get(3).map(|s| s.as_str()) == Some("none") { Durability::None } else { Durability::Immediate };
            let db = Database::create(&path).unwrap();
            bulk(&db, &mut rng);
            let mut lat = Vec::with_capacity(SMALL);
            for i in 0..SMALL {
                let t0 = Instant::now();
                let mut tx = db.begin_write().unwrap();
                tx.set_durability(durability).unwrap();
                {
                    let mut t = tx.open_table(T).unwrap();
                    let k = key(1 + (rng.next() % 8) as u32, rng.next() % 1_000_000_000_000, BULK + i as u64);
                    t.insert(&k[..], ()).unwrap();
                }
                tx.commit().unwrap();
                lat.push(t0.elapsed().as_secs_f64() * 1e6);
            }
            // one durable commit, so what none wrote is kept
            let tx = db.begin_write().unwrap();
            tx.commit().unwrap();
            lat.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let mut rl = Vec::with_capacity(1000);
            for _ in 0..1000 {
                let t0 = Instant::now();
                newest20(&db, 1 + (rng.next() % 8) as u32, rng.next() % 1_000_000_000_000);
                rl.push(t0.elapsed().as_secs_f64() * 1e6);
            }
            rl.sort_by(|a, b| a.partial_cmp(b).unwrap());
            drop(db);
            let mb = std::fs::metadata(&path).unwrap().len() as f64 / 1048576.0;
            println!("{:<9} {:<12} {:<9} | 1-key commit median {:8.1} us  p99 {:8.1} us | newest-20 range median {:5.1} us | file {:.0} MB",
                     "redb-5.0", args.get(3).map(|s| s.as_str()).unwrap_or("immediate"), "",
                     lat[SMALL / 2], lat[SMALL * 99 / 100], rl[500], mb);
        }
        "build" => {
            let db = Database::create(&path).unwrap();
            bulk(&db, &mut rng);
            println!("built {BULK} keys");
        }
        "scan" => match Database::open(&path) {
            Ok(db) => println!("{}", scan(&db)),
            Err(e) => println!("redb: open failed: {e}"),
        },
        "check" => match Database::open(&path) {
            Ok(mut db) => match db.check_integrity() {
                // only an undamaged file goes on to the scan (and its "read to the end" line)
                Ok(true) => println!("check_integrity: Ok(true); {}", scan(&db)),
                Ok(false) => println!("check_integrity: damage found and repaired"),
                Err(e) => println!("check_integrity: {e}"),
            },
            Err(e) => println!("redb: open failed: {e}"),
        },
        _ => eprintln!("usage: redb-eval bench|build|scan|check DIR [MODE]"),
    }
}
