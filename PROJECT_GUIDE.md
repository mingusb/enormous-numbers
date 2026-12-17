# Enormous finite numbers in Lean

How can you tell which of two numbers is larger when you cannot expand the digits of either?

This project defines 102 finite natural numbers and proves that each exceeds its predecessor. The first counts new observations in a tree game by setting binary digits. Later constructions use diagonal operators, higher function types and extremal combinatorics. A record means a new high for this sequence.

[Read the illustrated paper](FiniteRecords.pdf) · [Browse the record ledger](lean/RECORDS.md) · [Download the proof bundle](TreeColors.zip)

## What Lean checks

- The theorem `TreeColors.StrictOrder.allPairs` covers all 5,151 pairs of earlier and later entries. The later value is greater, equality is impossible, and the reversed comparison is false.
- Let $T(x)$ be a tower of $x$ twos. If the current gap were 4, even $T(4)=65,536$ would fall short of the following gap. Move ahead $k$ gaps and the new gap exceeds $k$ successive applications of $T$ to the earlier gap. The same is true for the integer ratios. See `TreeColors.Acceleration.gapHeights` and `TreeColors.Acceleration.ratioHeights`. Each covers all 5,050 pairs of the 101 jumps.
- For entries $a$ and $b$ in that order, `TreeColors.Acceleration.allMargins` proves $b-a>T(a)$ and $\lfloor b/a\rfloor>T(a)$. Every new entry must satisfy the same inequalities.
- Records 82 through 91 also compare their methods on identical data. See `TreeColors.Certificate.equalStart091` and the guide on page 105 of the paper.

## Independent definitions from record 92 onwards

The older sequence includes constructions that start from an earlier value. For every entry from 92 onwards, the files defining the number have their own import tree ending in Init. The comparison has access to the archive. For example, [record 92](lean/ColorKinetic.lean) counts permitted lighting patterns in a line of channels. Its [comparison](lean/KineticVictory.lean) uses a separate representation of the earlier entries. The defining modules for each record are listed in the [ledger](lean/RECORDS.md).

The current entry is `TreeColors.hundredSecondEntry`. The [standalone proof](lean/Standalone.lean) imports only Lean's built-in library. For a machine check with the pinned Lean toolchain, run

```sh
cd lean
sha256sum --check SHA256SUMS
lean -DwarningAsError=true Standalone.lean
```

The separate [set-theoretic benchmark](lean/TreeColorsVictory.lean) uses a specified interpretation of [Agustín Rayo's entry](https://web.mit.edu/arayo/www/bignums.html). No record definition refers to that interpretation. For this additional comparison, run `lake update`, `lake exe cache get` and `lake build` inside `lean/`.

## The first-page comparison

The violet diamonds share the record axis with the other points. Each links to a paper about a mathematical ingredient of that record. The page header identifies the ingredient, year and reference. [Download the citation table](PaperYears.csv) for the sources. The year follows the journal issue, proceedings or chapter cited. An open diamond marks a preprint and uses the year of the cited posting. The date describes the reference. It makes no claim about priority, the age of the problem or when a Lean proof was written.

The orange squares on the logarithmic right axis show Lean source lines introduced at each record. Select a point to see its count on the corresponding page. [Download the line counts](LeanLines.csv) for the exact numbers and module assignments. They come from the verified ZIP. A line counts if it contains Lean code, including an import or a proof step. Blank and comment-only lines are excluded, and each source module counts once. The combined file, global checks and separate external benchmark are excluded. The CSV also gives physical line counts including blanks and comments. The figure identifies the largest contribution (the first in case of a tie), sums the code counts and separately reports the full length of [Standalone.lean](lean/Standalone.lean), which replaces per-file imports, adds section comments and includes the shared checks. Its physical length counts every line. Regenerating the paper writes this table in the build directory.

The [Lean proof](lean/Opening.lean) checks the two ratios in the opening display. The model names 8 with room to spare, so the starting value simplifies to $2^R$. After building the benchmark, run `lake env lean -DwarningAsError=true Opening.lean` from `lean/`. The theorem `TreeColors.ArrowRows.singleLineRatios` checks the fully expanded expression.

## Reproduce this edition

The exact checked archive is [TreeColors.zip](TreeColors.zip). The [verification report](verification.json) records its SHA-256 and the inspected axiom dependencies. The [build log](verification.log) includes both the standalone check and the modular check. The electronic paper records the matching hash. The numbered tags preserve earlier editions.

The [paper sources](paper/) use pdfLaTeX. From the repository root run `python3 paper/build.py` with Python 3.10 or later, PyMuPDF and a TeX installation with mathpazo, algorithm, algpseudocode, TikZ and minted with its Lean 4 lexer. Mathematical pseudocode explains the constructions. The Lean declarations are authoritative.

## Credits

Brian Mingus · Cognatory, LLC

OpenAI Codex assisted with the mathematical constructions, Lean formalizations and writing. Lean checks the formal statements. Interpretation of the mathematics and the exposition remain separate questions.
