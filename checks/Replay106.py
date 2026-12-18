"""Reproduce the supplementary checks for the record-106 release.

Run from the public repository with Python 3.10+ and Lean 4.36.0. Use the
Lean4Lean revision listed in checks/README.md. Put lean4lean and nanoda_bin
on PATH, or set LEAN4LEAN and NANODA to absolute executable paths.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INPUTS = {
    "Number106": "1943089c61e1b9acf2622677d817d1bf37d6ca7963d35d5de059c935b2a1bd50",
    "Examples106": "73c04743f5f27cb2a4908afa1cb18385fae88a82d6b0d64614524600172d9228",
    "Standalone": "c177e25c5388932a3b30f660cf77d6e4638b65e130a5ae34f939d55637c6431c",
}
VIEWER_DIGEST = "410870ba67fef6292986bf2a92296b50100ad3486f7a20c753ca0031ed696026"
EXPORT_BASE = """Quot Quot.mk Quot.lift Quot.ind Classical.choice Quot.sound propext
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam""".split()
STANDARD = ["propext", "Quot.sound", "Classical.choice"]
ENV = dict(os.environ, LEAN_PATH=".", LEAN_ABORT_ON_PANIC="1",
           ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
L4L = os.environ.get("LEAN4LEAN", "lean4lean")
NANODA = os.environ.get("NANODA", "nanoda_bin")


def run(work, args, **kw):
    return subprocess.run(args, cwd=work, env=ENV, check=True, **kw)


def read_roots(work, module):
    return re.findall(r"^#print axioms ([^\s]+)$", (work / (module + ".lean")).read_text(),
                      re.MULTILINE)


def compile_module(work, module):
    src = module + ".lean"
    if module in ("Number106", "Standalone"):
        deps = run(work, ["lean", "--deps", src], stdout=subprocess.PIPE, text=True).stdout
        if {Path(p).name for p in deps.splitlines() if p} != {"Init.olean"}:
            raise RuntimeError("Unexpected imports in " + src)
    log = run(work, ["lean", "-DwarningAsError=true", "-o", module + ".olean", src],
              stdout=subprocess.PIPE, text=True).stdout
    wanted = read_roots(work, module)
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", log)
    deps = {key: {x.strip() for x in names.split(",") if x.strip()} for key, names in reports}
    if (len(wanted) != len(set(wanted)) or set(wanted) != set(deps)
            or any(s.difference(STANDARD) for s in deps.values())):
        raise RuntimeError("Missing or unexpected axiom report for " + module)
    print(f"{module} verified axiom reports: {len(wanted)}", flush=True)


def external(work, module):
    # Pass all listed roots explicitly. Reject any fourth axiom.
    roots = read_roots(work, module)
    if module == "Examples106":
        roots.insert(0, "TreeColors.hundredSixthEntry")
    if module == "Standalone" and len(set(roots)) != 2084:
        raise RuntimeError("Unexpected set of audited roots")
    config = {
        "use_stdin": True,
        "permitted_axioms": STANDARD,
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
        "pp_to_stdout": True,
    }
    cfg = work / "audit.json"
    cfg.write_text(json.dumps(config))
    graph = work / (module + ".ndjson")
    with graph.open("wb") as dest:
        run(work, ["leanexport", module, "--", *EXPORT_BASE, *roots], stdout=dest)
    digest = sha256()
    with graph.open("rb") as source:
        while part := source.read(1024 * 1024):
            digest.update(part)
    print(f"{module}: {len(roots)} roots, export SHA-256 {digest.hexdigest()}", flush=True)
    with graph.open("rb") as source:
        check = run(work, [NANODA, cfg], stdin=source, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, text=True)
    print(check.stdout.strip(), flush=True)
    if not re.search(r"Checked [1-9]\d* declarations with no errors", check.stdout):
        raise RuntimeError("No successful type-check report")
    if module == "Examples106":
        # A negative control on the same proof data. The declarations use
        # classical choice, so an allowlist that omits it must fail.
        config["permitted_axioms"] = STANDARD[:2]
        bad = work / "without-choice.json"
        bad.write_text(json.dumps(config))
        with graph.open("rb") as source:
            reject = subprocess.run([NANODA, bad], cwd=work, env=ENV, stdin=source,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if reject.returncode == 0 or 'unpermitted axiom "Classical.choice"' not in reject.stdout:
            raise RuntimeError("Axiom negative control did not fail as expected")
        print("Negative control rejected Classical.choice as expected.", flush=True)


def control(work):
    # Change just one instruction-width parameter in a private, disposable
    # module. Its public record declaration remains textually identical.
    text = (work / "Number106.lean").read_text()
    old = "def level : Nat := 32"
    if text.count(old) != 1:
        raise RuntimeError("Width control is stale")
    (work / "Perturbed.lean").write_text(text.replace(old, "def level : Nat := 31"))
    run(work, ["lean", "-DwarningAsError=true", "-o", "Perturbed.olean", "Perturbed.lean"],
        stdout=subprocess.PIPE)
    bad = subprocess.run(["lean", "-DwarningAsError=true", "--run", "Compare106.lean", "Perturbed"],
                         cwd=work, env=ENV, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if bad.returncode == 0 or "different checked terms: Dovetail.Code.level" not in bad.stdout:
        raise RuntimeError("Parameter negative control did not fail as expected")
    print("Negative control detected the changed instruction width.", flush=True)


def check_viewer(work):
    # Run the small viewer as published. The second compilation changes
    # ONLY its import to place the same source beside the general proofs.
    code = (ROOT / "Watch106.lean").read_bytes()
    if sha256(code).hexdigest() != VIEWER_DIGEST or not code.startswith(b"import Number106\n"):
        raise RuntimeError("Unexpected viewer source")
    (work / "Watch106.lean").write_bytes(code)
    (work / "CombinedView.lean").write_bytes(code.replace(b"import Number106\n",
                                                         b"import Standalone\n", 1))
    shutil.copyfile(HERE / "WatchProof.lean", work / "WatchProof.lean")
    for mod in ("Watch106", "CombinedView", "WatchProof"):
        compile_module(work, mod)
        for checker in ("leanchecker", L4L):
            run(work, [checker, mod])
    cmd = ["lean", "-DwarningAsError=true", "--run", "Watch106.lean"]
    run(work, cmd)  # raises on any disagreement in rounds 1, 2, 3
    sample = run(work, cmd + ["12", "111", "0L1", "1R0", "H", "0R0"],
                 stdout=subprocess.PIPE, text=True)
    if sample.stdout.strip() != "Round 12, slot 6990316408, cost 5. Bit 1. First halt at step 7, round 12.":
        raise RuntimeError("Unexpected answer to the two-state example")
    bad = subprocess.run(cmd + ["3", "", "H", "0R1"], cwd=work, env=ENV,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if bad.returncode != 2 or "Expected ROUND INPUT" not in bad.stderr:
        raise RuntimeError("Invalid one-state table was not rejected")
    external(work, "WatchProof")


def main():
    with TemporaryDirectory(prefix="replay106-") as tmp:
        work = Path(tmp)
        version = run(work, ["lean", "--version"], stdout=subprocess.PIPE, text=True).stdout
        if "version 4.36.0," not in version:
            raise RuntimeError("Use Lean 4.36.0 from the repository toolchain")
        print(version.strip(), flush=True)
        shutil.copyfile(HERE / "Compare106.lean", work / "Compare106.lean")
        for module, digest in INPUTS.items():
            src = module + ".lean"
            data = (ROOT / ("lean" if module == "Standalone" else ".") / src).read_bytes()
            if sha256(data).hexdigest() != digest:
                raise RuntimeError("Wrong source digest for " + src)
            (work / src).write_bytes(data)
            compile_module(work, module)
        run(work, ["lean", "-DwarningAsError=true", "--run", "Compare106.lean"])
        control(work)
        # Examples106 imports Number106. Give each file its own checker
        # process, so dependent environments are never replayed concurrently.
        for checker in ("leanchecker", L4L):
            for module in INPUTS:
                print(Path(checker).name, module, flush=True)
                run(work, [checker, module])
        for module in ["Examples106", "Standalone"]:
            external(work, module)
        check_viewer(work)
        print("All supplementary checks passed.")


if __name__ == "__main__":
    main()
