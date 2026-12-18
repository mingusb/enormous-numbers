# Independent checks for record 106

Start with the [isolated definition](../Number106.lean) and its [small examples](../Examples106.lean). Neither needs the comparison library. The [full proof](../lean/Standalone.lean) verifies the sequence through entry 106. These checks belong to the [record-106 edition](https://github.com/mingusb/enormous-numbers/tree/record-106).

## What the tests establish

- The compiler checks that the earlier sum is positive and that multiplying that sum by the certified power of ten still gives less than the last entry. `TreeColors.StrictOrder.places106` and `TreeColors.StrictOrder.separate106` bound the leading decimal zeros and give a distinct position for each job and word. `TreeColors.hundredSixthAnswer` recovers the exact first halt or certifies nonhalting on the covered range.
- [Compare106.lean](Compare106.lean) starts at the number and its reader. It visits the compiled declarations referenced by each type and body, including constructors and recursor rules. It checks their terms against the separately compiled, single-file sequence. Lean can share an identical pattern matcher or sparse case eliminator under different generated names. The comparison expands those bodies, ignores source annotations and compares terms up to bound variable names. It stops at matching Lean library imports. A mismatch names the affected declaration. This is a structural consistency check, separate from type checking.
- Lean's replay checker and an independently implemented Lean4Lean type checker replay the compiled declarations. Nanoda checks a term export in Rust. The isolated examples, combined proof and viewer theorems have separate exports. All three exports permit only `propext`, `Quot.sound` and `Classical.choice`. The optional set-theoretic benchmark uses Mathlib and belongs to the [main verification report](../verification.json).
- [Watch106.lean](../Watch106.lean) computes the state of one slot. The test builds the viewer first with the isolated definition, then with only the import line changed to reference the complete proof. [WatchProof.lean](WatchProof.lean) proves agreement of the bit and first observed halting time at every round after admission. The viewer also compares all 6,672 slots in the first three rows with actual complete histories, and rejects an invalid state transition.
- Two negative controls run in a temporary directory. Changing the instruction width from 32 to 31 leaves the public definition unchanged in the source but changes a dependency. The comparison must detect it. Removing classical choice from the permitted axioms must cause the example export to fail.

## Reproduction

Use Python 3.10 or later, Lean 4.36.0 with its `leanchecker` and `leanexport` executables, [Lean4Lean at d0d21c1](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436) with Batteries at `b4b25a3886a16daacaf6615c2eea7170a6e8f458`, and [Nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.17. Put the executables on PATH or set the absolute paths in `LEAN4LEAN` and `NANODA`. Run the following from the repository root. The first command needs only Python and Lean. It compares the viewer to a different finite simulator which stores the tape as a dictionary of cells indexed by signed integers. The second runs the complete replay.

```sh
python3 checks/Slots106.py
python3 checks/Replay106.py
```

The full replay checks the four source hashes, compiles the files from scratch, replays the proofs, and runs the negative controls. No network access is required once the tools are installed. Export digests may depend on the compiler build and on the order of the roots. The checked input hashes are the authoritative identities for this edition. The output of the main build is in [verification.log](../verification.log).

## Results

The Lean 4.36.0 checks on the pinned sources gave the following results.

| Check | Scope and outcome |
|---|---|
| Compiled number | Matched 194 record declarations, 13 declarations for the two shared data types, and 173 references to `Init`. |
| Compiled reader | Matched 41 record declarations and 148 references to `Init`. |
| Lean kernel replay | Accepted the definition, examples and entire combined module. |
| Lean4Lean | Accepted 455 declarations in the definition and examples, and 21,083 in the combined module. |
| Nanoda | Accepted 2,013 declarations from the five example roots and 24,001 from the 2,084 listed roots of the combined module. |
| Single-slot viewer | Replayed the viewer and its projection proofs. Nanoda accepted 2,499 declarations from the two projection theorems. |
| Independent simulation | All 1,277 cases agreed on slot and first observed halt. In 611 cases a halt occurred within the finite budget. |
| Negative controls | Detected the change to `Dovetail.Code.level` and rejected the export with classical choice disallowed. |

The main sequence and the viewer were checked in separate runs against the same compiled sequence. The published script runs these checks in succession. It replays each module in its own process. Running Lean4Lean on a module and its importer together caused an intermittent crash in the checker during testing. The separate checks use the same files and the same type checker.

The counts have different scopes. Lean4Lean replays declarations in the supplied modules. Nanoda follows dependencies from the requested names, including library declarations. The compiled comparison counts each name once per starting point after expanding the generated cases. The counts cannot be added to obtain a total.

The checks verify proofs about a finite mathematical definition. They do not evaluate its full stopping round or print the integer. The scheduler and reader are executable on finite snapshots. The small example uses a separate proof to identify its exact stopping round.
