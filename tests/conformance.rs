//! Runs the language conformance suite (conformance/run.mjs) against the
//! `pud` binary built by Cargo. Needs Node.js 22 or newer, like `pud test`.

use std::fs;
use std::path::Path;
use std::process::Command;

#[test]
fn conformance_suite() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let status = Command::new("node")
        .arg(root.join("conformance/run.mjs"))
        .args(["--pud", env!("CARGO_BIN_EXE_pud"), "--strict-coverage"])
        .current_dir(root)
        .status()
        .expect("could not start `node`; the conformance suite needs Node.js 22 or newer");
    assert!(status.success(), "conformance suite failed; see the report above");
}

#[test]
fn conformance_filter_requires_a_match_unless_listing() {
    let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("conformance/run.mjs");
    let pud = env!("CARGO_BIN_EXE_pud");
    let run = |compiler: &str, args: &[&str]| {
        Command::new("node")
            .arg(&runner)
            .args(["--pud", compiler])
            .args(args)
            .output()
            .unwrap()
    };

    let missing = "no-such-conformance-case";
    let rejected = run(pud, &["--filter", missing]);
    let stderr = String::from_utf8_lossy(&rejected.stderr);
    assert_eq!(rejected.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains(missing), "{stderr}");

    let listed = run("./missing-pud", &["--list", "--filter", missing]);
    assert!(listed.status.success(), "{listed:?}");
    assert!(listed.stdout.is_empty());

    let case = "check_subcommand.pud";
    let matched = run(pud, &["--filter", missing, "--filter", case]);
    assert!(matched.status.success(), "{matched:?}");
    assert!(String::from_utf8_lossy(&matched.stdout).contains(case));
}

#[test]
fn conformance_validates_case_headers() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir =
        std::env::temp_dir().join(format!("puddi-conformance-headers-{}", std::process::id()));
    let cases = dir.join("conformance/cases");
    let runner = dir.join("conformance/run.mjs");
    let case = cases.join("headers.pud");
    fs::create_dir_all(&cases).unwrap();
    fs::copy(root.join("conformance/run.mjs"), &runner).unwrap();
    fs::copy(root.join("SPEC.md"), dir.join("SPEC.md")).unwrap();

    let rejected = [
        ("env: FLAG", "env"),
        ("env: =value", "env"),
        ("exit: 1oops", "exit"),
    ]
    .map(|(header, field)| {
        fs::write(
            &case,
            format!("// spec: 10.2\n// {header}\nfn main() {{}}\n"),
        )
        .unwrap();
        let output = Command::new("node")
            .arg(&runner)
            .arg("--list")
            .output()
            .unwrap();
        (header, field, output)
    });

    fs::write(
        &case,
        r#"// spec: 10.2
// host: node
// env: PUDDI_HEADER_TEST=
// exit: +7
import std.env

fn main() {
    assert_eq(env.get("PUDDI_HEADER_TEST"), Some(""))
    env.exit(7)
}
"#,
    )
    .unwrap();
    let accepted = Command::new("node")
        .arg(&runner)
        .args(["--pud", env!("CARGO_BIN_EXE_pud")])
        .env("PUDDI_HEADER_TEST", "inherited")
        .output()
        .unwrap();
    fs::remove_dir_all(&dir).unwrap();

    for (header, field, output) in rejected {
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{header}: {stderr}");
        assert!(
            stderr.contains(&format!(
                "conformance/cases/headers.pud: invalid `{field}:`"
            )),
            "{header}: {stderr}"
        );
    }
    assert!(
        accepted.status.success(),
        "{}{}",
        String::from_utf8_lossy(&accepted.stdout),
        String::from_utf8_lossy(&accepted.stderr)
    );
}
