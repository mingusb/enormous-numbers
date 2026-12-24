# Comparisons for Enormous Finite Numbers in Lean

The paper numbers the entries from 1 to 16. These are entries 92 through 107 of the original catalogue, in order. The original list is zero-based in Lean, so the value for paper index i occurs at list index 90 + i. Both builds use Lean 4.36.0.

| Result | Lean theorem | Interpretation |
| --- | --- | --- |
| Busy Beaver and Beeping Busy Beaver | [DirectBounds.beavers](DirectBounds.lean) | Every entry exceeds BB(100) and BBB(1000). A computation starts on a blank two-way binary tape. The halting step counts. A beep occurs on exit from the marked state, including an exit that halts. |
| Iterated Busy Beaver | [BlogChecks.record092 through record107](EveryRecord.lean) | The stronger check starts at 100 and applies BB a total of BB(100) times. |
| Ordered tree game (original entry 6) | [GardenNumber.exactMaximum and GardenNumber.allSixteen](GardenNumber.lean) | The ordered tree game begins with the fifth entry of the original catalogue as budget. The maximum number of legal turns is the sixth entry. |
| Rayo's number in the chosen structure | [RayoBound.compared and RayoBound.allSixteen](RayoBound.lean) | The strict symbol cutoff in the [Big Number Duel](https://web.mit.edu/arayo/www/bignums.html) is interpreted in Mathlib's ZFSet at universe level zero. The translation preserves truth and free variables, and rank is bounded by symbol count. |
| TREE(3) | [TreeNumber.named and TreeNumber.allSixteen](TreeNumber.lean) | The rank-19 formula expresses the maximum for [Friedman’s three-color problem](https://fomarchive.ugent.be/2006-March/010279.html). The Lean statement takes the maximum property as a hypothesis. Its existence follows from the finite form of Kruskal's theorem. |
| The final pair | [FinalPair.direct](FinalPair.lean) | The numeral wire alone proves that the sixteenth integer is larger than the fifteenth. |

## Order among the comparison numbers

* [BeaverOrder.concrete](BeaverOrder.lean) proves `BBB 1000 > BB 100`. Replace every halt by a move to a fresh marked state and halt on the next step. The padded machine has 1,000 working states.
* [BenchmarkOrder.aboveTree](BenchmarkOrder.lean) proves `rayoBits > n` for any n with the defining maximum property of TREE(3). The translated formula checked by `BenchmarkOrder.symbolCount` has 44,406 symbols in the chosen set language.

## Large Number Garden Number

The ordered tree game called `Garden.run` in the catalogue and the [Large Number Garden Number](LargeNumberGarden.lean) are different constructions. The latter comes from P進大好きbot, [高階集合論を超えた1階述語論理](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:P%E9%80%B2%E5%A4%A7%E5%A5%BD%E3%81%8Dbot/%E9%AB%98%E9%9A%8E%E9%9B%86%E5%90%88%E8%AB%96%E3%82%92%E8%B6%85%E3%81%88%E3%81%9F1%E9%9A%8E%E8%BF%B0%E8%AA%9E%E8%AB%96%E7%90%86), Japanese Googology Wiki, 3 December 2019, revised 19 October 2023 (page 4273, revision 61601).

For each universe index i and formula code p, `Garden.Source.names` checks that a formula picks out a unique object in U(CNF(i)) and that this object is a natural number. `Garden.Source.lookup_iff` proves that the resulting table I(i,p) contains exactly those definitions. For input n, the function f sums the distinct values obtained with i and p both below n. The number is the tenth iterate of f at `10 ↑^10 10`. The theorem `Garden.Source.summands` characterizes all positive summands in terms of satisfaction. An extra zero has no effect on the sum.

* `Garden.Source.direct` proves `A j > G S` for each j from 1 through 16 via `Garden.allSixteen` if every individual output in the tenth sum is below 2^(2^B), where B is the paper's rank bound. `Garden.obstruction` gives the necessary witness if the comparison fails.
* `Garden.firstGreater` gives a separate sufficient condition on the number of rounds needed to realize f as a channel.
* These results are conditional. The file takes the interpretation as input. It does not construct the source's hierarchy of universes or establish either condition for that hierarchy.

## Reproduction

Run the following blocks from the repository root. Use separate module paths for the original catalogue and the sixteen-entry archive because the two builds share declaration names.

### Original catalogue

The first group uses the original [Standalone.lean](../lean/Standalone.lean). Its SHA-256 is e82028df9126bd1234dce3acb59e65210edb659802861dfa3368a37c92256661.

    (cd lean && lean -o Standalone.olean Standalone.lean)
    (
      set -e
      export LEAN_PATH="$PWD/lean:$PWD/comparisons"
      cd comparisons
      for mod in GardenNumber Aaronson107 BoardTransfer BinaryRules Transcript BeaverTransfer EveryRecord DirectBounds BeaverOrder
      do
        lean -s 65536 -o "$mod.olean" "$mod.lean"
        leanchecker "$mod"
      done
    )

The [board transfer](BoardTransfer.lean) matches finite ordinals and relations. [BinaryRules](BinaryRules.lean) and [Transcript](Transcript.lean) transfer machines and complete runs. [BeaverTransfer](BeaverTransfer.lean) proves preservation of the two graphs with 27 rounds available. The supplementary direct comparison uses the same BB definition as [Aaronson107](Aaronson107.lean).

### Sixteen-entry archive

Download the [paper's Lean proof archive](https://github.com/mingusb/enormous-numbers/releases/download/lean-sixteen-v1/Enormous-Finite-Numbers-in-Lean-Proofs.zip). Follow ESM_1/README.md through the full Mathlib build. Set ESM to the absolute path of the extracted ESM_1 directory and keep the exported MATH16 path.

    (
      set -e
      export LEAN_PATH="$PWD/comparisons:$ESM/build:$MATH16"
      cd comparisons
      for mod in RankRayoModel RayoBound TreeNumber FinalPair LargeNumberGarden BenchmarkOrder
      do
        lean -s 65536 -o "$mod.olean" "$mod.lean"
        leanchecker "$mod"
      done
    )

The final declarations print their axiom dependencies. The check uses propositional extensionality, classical choice and quotient soundness.
