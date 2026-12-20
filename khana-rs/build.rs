//! With the feature sara-plan: compiles the planner sara2c made (sara/gen, see sara/generate.sh) into the crate.

use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if std::env::var_os("CARGO_FEATURE_SARA_PLAN").is_none() {
        return;
    }
    let source = "../sara/gen/SaraPlan_sara.c";
    println!("cargo:rerun-if-changed={source}");
    let out = std::env::var("OUT_DIR").expect("cargo sets OUT_DIR");
    let (object, library) = (format!("{out}/sara_plan.o"), format!("{out}/libsara_plan.a"));
    run(Command::new("cc").args(["-std=c2x", "-O2", "-fPIC", "-c", source, "-o", &object]));
    run(Command::new("ar").args(["crs", &library, &object]));
    println!("cargo:rustc-link-search=native={out}");
    println!("cargo:rustc-link-lib=static=sara_plan");
}

fn run(c: &mut Command) {
    assert!(c.status().is_ok_and(|s| s.success()), "{c:?} failed (has sara/generate.sh been run?)");
}
