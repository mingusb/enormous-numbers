# Enormous Finite Numbers in Lean

Online Resource 1 · Lean 4.36.0  
Brian Mingus · Cognatory, LLC · Denver, Colorado, USA  
Correspondence · brian@cognatory.com

## Reading the formalization

Start with [Sixteen.lean](proof/Sixteen.lean). The list is indexed from 1 to 16. The sixteen index lemmas identify each integer with its defining expression in the Lean sources.

| Result | Where to look |
| --- | --- |
| Lower bound on the first integer | Sixteen.lamp |
| One full block of growth at every step | Sixteen.adjacent |
| Strict order for every pair | Sixteen.strict |
| Direct comparison of the first two integers | Sixteen.comparison in [Order.lean](proof/Order.lean) |
| Bounds for the last three integers | Sixteen.populationBound, Sixteen.historyBound and Sixteen.lastComparison in Order.lean |
| Identification of the last integer | Sixteen.terminal |
| Extension by a new construction | Enormous.Challenge.next in [Extension.lean](proof/Extension.lean) |
| Expressibility in the fixed set-theoretic language | Enormous.allNames and Enormous.repeated |

The order proof uses all fifteen adjacent comparisons. The definition audit traces the dependencies of each integer and checks all 240 ordered pairs of different definitions. No definition depends on another integer in the list. Judging whether the mathematical methods are original requires a separate reading of the constructions. The extension theorem takes the originality judgment as an input.

## Reproducing the checks

Use a fresh extraction on Linux with Python 3.11 or later and Lean 4.36.0. The directory contains an elan toolchain file. The following commands run in the directory containing **verify.py**.

```sh
sha256sum -c checksums.sha256
python3 -u verify.py
```

This builds the 22 core modules using Lean alone. The second step below includes four modules using Mathlib, the axiom reports and the dependency audit. Run these commands from the same directory with Git, elan and Lake installed.

```sh
root="$PWD"
deps="$(mktemp -d)"
git clone https://github.com/leanprover-community/mathlib4.git "$deps/mathlib4"
cd "$deps/mathlib4"
git checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lake exe cache get Mathlib.SetTheory.ZFC.Basic Mathlib.Data.Finset.Lattice.Fold \
  Mathlib.Data.Finset.NAry Mathlib.Data.Fintype.EquivFin
export MATH16="$(lake env printenv LEAN_PATH | python3 -c 'import os,sys; print(os.pathsep.join(os.path.abspath(p) for p in sys.stdin.read().strip().split(os.pathsep) if p))')"
cd "$root"
python3 -u verify.py --all
```

If compiled dependencies are unavailable, run `lake build` on the same four Mathlib modules from the Mathlib directory. The default number of Lean worker threads is six. Supply `-j 2` to use two threads.

## Independent checks

The complete check adds the Lean 4.36.0 tools **leanchecker** and **leanexport**, [Lean4Lean](https://github.com/digama0/lean4lean) and [Nanoda](https://github.com/ammkrn/nanoda_lib). Use the same shell as the Mathlib step, with Cargo and a Rust toolchain installed. To run all the checks in a single pass, omit the earlier calls to **verify.py** and run this last command after setting up the dependencies.

```sh
git clone https://github.com/digama0/lean4lean.git "$deps/lean4lean"
(cd "$deps/lean4lean" && git checkout --detach d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436 && lake build lean4lean)
export LEAN4LEAN="$deps/lean4lean/.lake/build/bin/lean4lean"
git clone https://github.com/ammkrn/nanoda_lib.git "$deps/nanoda"
(cd "$deps/nanoda" && git checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25 && cargo build --release --bin nanoda_bin)
export NANODA="$deps/nanoda/target/release/nanoda_bin"
python3 -u verify.py --external
```

LeanChecker and Lean4Lean replay all 26 modules. Nanoda checks the transitive dependencies of the 88 core declarations in [roots.txt](results/roots.txt), together with the specified primitives. The export excludes the four Mathlib modules. Permitted axioms are propositional extensionality, quotient soundness and classical choice. A negative control requires Nanoda to reject the same export when classical choice is disallowed.

The [recorded run](checks.log) includes 20 axiom reports, 12,894 project declarations in the dependency analysis and 14,740 declarations in the independent export, including imported dependencies. The two counts describe different sets. [Results](results/) contains source digests, replay results, the explicit dependency graph and the pairwise checks. A new run writes separate files in **audit/** and **build/**. To force every replay, start in a fresh extraction.

