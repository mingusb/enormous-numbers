# Checking record 107

[Number107.lean](../Number107.lean) defines one natural number using just Lean's built-in library. [Standalone.lean](../lean/Standalone.lean) proves the minimum deck formula, compares the number with the first 106 entries and proves that the gaps and integer ratios grow. [CoinTrees107.lean](../lean/CoinTrees107.lean) imports the combined proof and gives the exact worst-case and mean costs in fair coin tosses, allowing early answers.

## Start with a small experiment

```sh
python3 checks/Returns107.py 4 --table
python3 checks/Returns107.py 6 4 --rule
python3 checks/Returns107.py --check
```

[Returns107.py](Returns107.py) takes even **step counts**. Each ticket records which walkers were home after each pair of steps. For six and four steps the 1,024 paths give 32 different tickets. The smallest deck contains 128 tickets counting repeats. Both walkers finish at home on 15 tickets. The reduced fraction 15/128 rules out every smaller deck even for that single question.

The test checks every path directly and by a second method that groups partial paths by position and history. It verifies the multiplicity of every ticket, the denominator of the final event and the size formula in 335 experiments covering 873,005 paths and 12,801 history counts. This includes the empty experiment, zero steps and identical walk lengths. The finite tests complement the proof for arbitrary lengths. Use `--bits-only` to get the exponent from the formula without enumerating the paths.

The `--rule` option prints an optimal stopping rule for the single question. The letters T and H specify the flips that have been seen when the rule answers. For a reduced probability with denominator $M$ the least possible mean is $2-2/M$. Seven flips in the worst case give a minimum mean of $127/64$ in the six- and four-step example. This formula concerns a single yes/no answer. The entire history has the same worst-case cost but the proof of the mean uses just two possible answers.

For an independent check of this average, the test enumerates all 65,814 binary answer tables of heights zero through four. At every table it stops as soon as all completions agree. For each probability it compares the lowest total number of reads to the rule's exact mean multiplied by the number of tapes. The Lean proofs `meanMinimum`, `identifies107` and `bestDepth` treat arbitrary finite heights symbolically.

## Check the probability theorem in a single file

The [short proof](../WalkProof107.lean) begins with the exact bytes of the isolated definition. The rest is extracted from the checked archive. It imports only `Init`. It proves the walk semantics, the wire count, the optimal deck size and fair-coin costs for record 107 in 1,754 lines. It cannot establish the comparison with earlier records because those numbers are absent.

```sh
lean -DwarningAsError=true WalkProof107.lean
python3 checks/Isolate107.py
```

The second command reconstructs the file in memory from the checked modules and compares every byte. With the additional checkers below, `python3 checks/Isolate107.py --replay` also recompiles and replays the file. See the [extraction script](Isolate107.py) and [short proof log](Isolate107.log).

## Reproduce the proofs

From the repository root, the following checks use only Lean 4.36.0 and standard shell tools.

```sh
lean -DwarningAsError=true -o Number107.olean Number107.lean
LEAN_PATH=. lean -DwarningAsError=true Examples107.lean
cd lean
sha256sum --check SHA256SUMS
lean -DwarningAsError=true -o Standalone.olean Standalone.lean
LEAN_PATH=. lean -DwarningAsError=true CoinTrees107.lean
```

The [verification report](../verification.json) records 2,147 axiom reports for the standalone sequence, 2,260 for the modular build including the additional Mathlib comparison and 21 for the fair-coin proofs. All 2,147 shared reports agree. The [build log](../verification.log) records the checks. The [project guide](../PROJECT_GUIDE.md) explains how to reproduce the optional Mathlib benchmark separately.

### Additional checkers

Use Python 3.10 or later, Lean 4.36.0 with its `leanchecker` and `leanexport` executables, [Lean4Lean at d0d21c1](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436) with Batteries at `b4b25a3886a16daacaf6615c2eea7170a6e8f458`, and [Nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.17. Put the executables on PATH or set the absolute paths in `LEAN4LEAN` and `NANODA`. Run this command from the repository root.

```sh
python3 checks/Replay107.py
```

[Replay107.py](Replay107.py) verifies the four source hashes for the [record-107 edition](https://github.com/mingusb/enormous-numbers/tree/record-107), compiles them in an empty temporary directory and checks every requested axiom report. No network is needed once the tools are installed. The [replay log](Replay107.log) records the results and the digests of the term exports. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. All declarations are checked symbolically. These programs do not expand the full integer or enumerate its full deck.

[Compare107.lean](Compare107.lean) starts at `TreeColors.hundredSeventhEntry`. It compares the types, bodies, constructors and recursor rules reachable from that definition in the isolated and combined files. It expands generated case matchers, ignores source annotations and matches bound variables up to renaming. It stops at matching imports from `Init`. Besides the new declarations, the only project names permitted in the definition are the two raw data types `Fusion.Dot` and `Fusion.Shape` and their generated declarations.

The comparison matched 52 record declarations, 12 declarations for those data types and 116 library references. It detected both deliberate changes, one to the initial depth and one to the test for a return home. Nanoda rejected the example export when classical choice was removed from the permitted axioms.

| Source | Lean replay | Lean4Lean declarations | Nanoda declarations |
|---|---|---:|---:|
| [Self-contained probability proof](../WalkProof107.lean) | Passed | 467 | 2,728 from 35 roots |
| [Isolated definition](../Number107.lean) | Passed | 149 | Included with examples |
| [Examples](../Examples107.lean) | Passed | 11 | 890 from 4 roots |
| [Sequence](../lean/Standalone.lean) | Passed | 22,324 | 25,276 from 2,147 roots |
| [Fair-coin trees](../lean/CoinTrees107.lean) | Passed | 114 | 23,195 from 21 roots |

Lean4Lean replays each module in a separate process. Its default reduction budget timed out on the long device list in `ReturnLaw.Clock.Chart.devicesStock`. The script raises the limit to `--config:lazyDelta=8192` for the combined module. Nanoda checks an export starting at the listed declarations and follows their dependencies, including library terms. The exports overlap, so the counts cannot be added.

### Replay from an empty environment

Both Lean replay executables also accepted the short proof and the full fair-coin module with `--fresh`. This mode starts with an empty kernel environment and replays the imports along with the chosen module. For `CoinTrees107` the imports include all of `Standalone`. This additional run covers the core development. The Mathlib benchmark is checked separately in the modular build.

```sh
lean -DwarningAsError=true -o WalkProof107.olean WalkProof107.lean
LEAN_PATH=. leanchecker --fresh --verbose WalkProof107
LEAN_PATH=. leanchecker-paranoid --fresh --verbose WalkProof107
cd lean
lean -DwarningAsError=true -o Standalone.olean Standalone.lean
LEAN_PATH=. lean -DwarningAsError=true -o CoinTrees107.olean CoinTrees107.lean
LEAN_PATH=. leanchecker --fresh --verbose CoinTrees107
LEAN_PATH=. leanchecker-paranoid --fresh --verbose CoinTrees107
```

Each code block assumes a fresh shell in the repository root. The checker results establish the stated mathematical propositions in the chosen foundations. They do not test historical priority or measure the actual execution time of the enormous experiment.

To reproduce the preceding record's exact replay, use the [record-106 tag and its instructions](https://github.com/mingusb/enormous-numbers/tree/record-106/checks). Its replay script pins the earlier combined proof by hash.
