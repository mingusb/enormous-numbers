"""Reproduce the supplementary checks for the record-107 release.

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
    "Number107": "f91b74c9556883fa33da659a6a779ca2aa20132412970204ff1ae95ea4f1a468",
    "Examples107": "48963bcebed6010ff0165a7dbe14ccd068ec985d0c2963900b2f9e609717d500",
    "Standalone": "e82028df9126bd1234dce3acb59e65210edb659802861dfa3368a37c92256661",
}
COIN_DIGEST = "f51daa6bfb7f118e538cc92cc74b60a78c500d1030bdd8edcb3349c3237fe18e"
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
    if module in ("Number107", "Standalone"):
        deps = run(work, ["lean", "--deps", src], stdout=subprocess.PIPE, text=True).stdout
        if {Path(p).name for p in deps.splitlines() if p} != {"Init.olean"}:
            raise RuntimeError("Unexpected imports in " + src)
    try:
        log = run(work, ["lean", "-DwarningAsError=true", "-o", module + ".olean", src],
                  stdout=subprocess.PIPE, text=True).stdout
    except subprocess.CalledProcessError as failure:
        for line in (failure.stdout or "").splitlines():
            if "error" in line or "warning" in line:
                print(line, flush=True)
        raise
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
    if module == "Examples107":
        roots.insert(0, "TreeColors.hundredSeventhEntry")
    if module == "Standalone" and len(set(roots)) != 2147:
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
    if module == "Examples107":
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
    # Keep the final statement fixed but change two different dependencies.
    text = (work / "Number107.lean").read_text()
    for old, new, name in [
        ("survey (2^64)", "survey (2^63)", "ReturnLaw.first"),
        ("heads (w.take (2 * i)) = i)", "heads (w.take (2 * i)) = i + 1)", "ReturnLaw.home"),
    ]:
        if text.count(old) != 1:
            raise RuntimeError("Stale negative control for " + name)
        (work / "Perturbed.lean").write_text(text.replace(old, new))
        run(work, ["lean", "-DwarningAsError=true", "-o", "Perturbed.olean", "Perturbed.lean"],
            stdout=subprocess.PIPE)
        bad = subprocess.run(["lean", "-DwarningAsError=true", "--run", "Compare107.lean", "Perturbed"],
                             cwd=work, env=ENV, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if bad.returncode == 0 or ("different checked terms: " + name) not in bad.stdout:
            raise RuntimeError("Mutation not detected for " + name + "\n" + bad.stdout)
        print("Negative control detected the change to " + name, flush=True)


def check_coins(work):
    module = "CoinTrees107"
    src = module + ".lean"
    body = (ROOT / "lean" / src).read_bytes()
    if sha256(body).hexdigest() != COIN_DIGEST or not body.startswith(b"import Standalone\n"):
        raise RuntimeError("Wrong source for " + module)
    (work / src).write_bytes(body)
    compile_module(work, module)
    for checker in ("leanchecker", L4L):
        print(Path(checker).name, module, flush=True)
        run(work, [checker, module])
    external(work, module)


def main():
    with TemporaryDirectory(prefix="replay107-") as tmp:
        work = Path(tmp)
        version = run(work, ["lean", "--version"], stdout=subprocess.PIPE, text=True).stdout
        if "version 4.36.0," not in version:
            raise RuntimeError("Use Lean 4.36.0 from the repository toolchain")
        print(version.strip(), flush=True)
        shutil.copyfile(HERE / "Compare107.lean", work / "Compare107.lean")
        for module, digest in INPUTS.items():
            src = module + ".lean"
            data = (ROOT / ("lean" if module == "Standalone" else ".") / src).read_bytes()
            if sha256(data).hexdigest() != digest:
                raise RuntimeError("Wrong source digest for " + src)
            (work / src).write_bytes(data)
            compile_module(work, module)
        run(work, ["lean", "-DwarningAsError=true", "--run", "Compare107.lean"])
        control(work)
        # Examples107 imports Number107. Give each file its own checker
        # process, so dependent environments are never replayed concurrently.
        for checker in ("leanchecker", L4L):
            for module in INPUTS:
                print(Path(checker).name, module, flush=True)
                # The network uses a long list of named device types. Give
                # Lean4Lean enough reduction steps for those projections.
                flags = ["--config:lazyDelta=8192"] if checker == L4L and module == "Standalone" else []
                run(work, [checker, *flags, module])
        for module in ["Examples107", "Standalone"]:
            external(work, module)
        check_coins(work)
        print("All supplementary checks passed.")


if __name__ == "__main__":
    main()
