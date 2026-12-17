# Enormous finite numbers in Lean

How can you tell which of two numbers is larger when you cannot expand the digits of either?

This project defines 4 finite natural numbers and proves that each exceeds its predecessor. The first counts new observations in a tree game by setting binary digits. Later constructions use diagonal operators, higher function types and extremal combinatorics. A record means a new high for this sequence.

The current entry is `TreeColors.fourthEntry`. The [standalone proof](lean/Standalone.lean) imports only Lean's built-in library. For a machine check with the pinned Lean toolchain, run

```sh
cd lean
sha256sum --check SHA256SUMS
lean -DwarningAsError=true Standalone.lean
```

The separate [set-theoretic benchmark](lean/TreeColorsVictory.lean) uses a specified interpretation of [Agustín Rayo's entry](https://web.mit.edu/arayo/www/bignums.html). No record definition refers to that interpretation. For this additional comparison, run `lake update`, `lake exe cache get` and `lake build` inside `lean/`.

## Credits

Brian Mingus · Cognatory, LLC

OpenAI Codex assisted with the mathematical constructions, Lean formalizations and writing. Lean checks the formal statements. Interpretation of the mathematics and the exposition remain separate questions.
