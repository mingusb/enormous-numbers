# Enormous finite numbers in Lean

How can you tell which of two numbers is larger when you cannot expand the digits of either?

This project defines 105 finite natural numbers and proves that each exceeds its predecessor. The first counts new observations in a tree game by setting binary digits. Later constructions use diagonal operators, higher function types and extremal combinatorics. A record means a new high for this sequence.

[Read the illustrated paper](FiniteRecords.pdf) · [Browse the record ledger](lean/RECORDS.md) · [Download the proof bundle](TreeColors.zip)

## Record 105 · A population of colliding functions

[Number105.lean](Number105.lean) stands on its own. Its only import is `Init`. It contains eight sections taken verbatim from the verified source modules. It takes no previous number, growth rule or index as input. Two particles start each experiment. A pulse keeps the population and produces one new particle for every ordered pair in every one of 262 channels. A product can itself act on other functions.

Only the comparison mentions record 104. The first experiment sums all numerical responses. The proof identifies a contribution equal to record 104 among those responses. Deleting the comparison leaves the same two experiments and the same result.

**How small is record 104 beside it?** Write $a=A_{104}$. Start at $a$. At each step, put the current number $x$ of Knuth arrows between two copies of $x$. After $a$ steps call the answer $y$. The positive fraction $a/A_{105}$ has at least $y+1$ zeros after the decimal point before its first nonzero digit.

$K(x)=x\uparrow^x x,\qquad y=K^{[a]}(a),\qquad 0<a\cdot 10^{y+1}<A_{105}.$

[The exact comparison](lean/FusionShadow.lean) is `TreeColors.hundredFifthShadow`. A stronger [decimal estimate](lean/FusionDecimal.lean) holds at every precision through `zeros105`. The [simulation](lean/FusionSimulation.lean) and [growth argument](lean/FusionTrajectory.lean) explain how to compare two independently specified numbers. Section 105 on page 106 gives the algorithm. The guide on pages 110–112 explains the proof.

To check the definition and two small counts without any earlier record, run these commands in the repository root with Lean 4.36.0.

```sh
lean --deps Number105.lean
lean -DwarningAsError=true -o Number105.olean Number105.lean
LEAN_PATH=. lean -DwarningAsError=true Examples105.lean
```

The dependency report names only `Init.olean`. [Examples105.lean](Examples105.lean) includes the full body of [FusionCounts.lean](lean/FusionCounts.lean). It verifies 1,050 particles after the first pulse and 288,856,050 after the second. These are particle counts. The same file checks the first three returns 1, 8 and 2,048 with no pulses. In general, evaluating the responses uses classical mathematics. The SHA-256 of the isolated definition is `e06ddde9df38bcaacccb0e372cf73b1304b98213e4fb4f6325f841a24ab54052`.

## Record 104 · A tree that rebuilds its own growth rule

[Number104.lean](Number104.lean) gives the definition of record 104 in one file. It imports `Init`. Its twelve sections are extracted verbatim from the defining modules. To check it independently with Lean 4.36.0, use `lean -DwarningAsError=true Number104.lean` from the repository root. The complete proof of its size is in [Standalone.lean](lean/Standalone.lean).

Let $a$ be the value of record 103. Start at $a$. At each step, take the current value $x$ and put $x$ Knuth arrows between two copies of $x$. Repeat for $a$ steps, and call the result $y$. Even $2^y$ is smaller than the gap from 103 to 104 **and** their integer ratio. See [CanopyMargin.lean](lean/CanopyMargin.lean) for the precise theorem `hundredFourthArrowMargins`. The stronger comparison in [CanopyDistance.lean](lean/CanopyDistance.lean) upgrades the operation itself along a path in a well-founded tree. The paper explains both bounds starting on page 105.

The construction uses classical tests of accessibility. Lean checks the value's type and the comparisons symbolically. The tests do not provide an algorithm for printing the digits. There is no greatest finite natural number.

[Examples104.lean](Examples104.lean) proves the formula for the simple tree on page 105 for every input. It also checks that changing the order of two children in the worked example changes the answer from 4,096 to 131,072. Run these optional examples with Lean 4.36.0 from the repository root.

```sh
lean -DwarningAsError=true -o Number104.olean Number104.lean
LEAN_PATH=. lean -DwarningAsError=true Examples104.lean
```

The examples are separate from the certified archive. They import the compact definition. The full comparison proof has no dependency on these examples.

## What Lean checks

- The theorem `TreeColors.StrictOrder.allPairs` covers all 5,460 pairs of earlier and later entries. The later value is greater, equality is impossible, and the reversed comparison is false.
- Let $T(x)$ be a tower of $x$ twos. If the current gap were 4, even $T(4)=65,536$ would fall short of the following gap. Move ahead $k$ gaps and the new gap exceeds $k$ successive applications of $T$ to the earlier gap. The same is true for the integer ratios. See `TreeColors.Acceleration.gapHeights` and `TreeColors.Acceleration.ratioHeights`. Each covers all 5,356 pairs of the 104 jumps.
- For entries $a$ and $b$ in that order, `TreeColors.Acceleration.allMargins` proves $b-a>T(a)$ and $\lfloor b/a\rfloor>T(a)$. Every new entry must satisfy the same inequalities.
- Records 82 through 91 also compare their methods on identical data. See `TreeColors.Certificate.equalStart091` and the paper's guide to the green dots.

## Independent definitions from record 92 onwards

The older sequence includes constructions that start from an earlier value. For every entry from 92 onwards, the files defining the number have their own import tree ending in Init. The comparison has access to the archive. For example, [record 92](lean/ColorKinetic.lean) counts permitted lighting patterns in a line of channels. Its [comparison](lean/KineticVictory.lean) uses a separate representation of the earlier entries. The defining modules for each record are listed in the [ledger](lean/RECORDS.md).

The current entry is `TreeColors.hundredFifthEntry`. The [standalone proof](lean/Standalone.lean) imports only Lean's built-in library. For a machine check with the pinned Lean toolchain, run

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
