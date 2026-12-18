# Enormous finite numbers in Lean

How can you tell which of two numbers is larger when you cannot expand the digits of either?

This project defines 107 finite natural numbers and proves that each exceeds its predecessor. The first counts new observations in a tree game by setting binary digits. Later constructions use diagonal operators, higher function types and extremal combinatorics. A record means a new high for this sequence.

[Read the illustrated paper](FiniteRecords.pdf) · [Browse the record ledger](lean/RECORDS.md) · [Download the proof bundle](TreeColors.zip)

## Record 107 · The price of remembering every return

How many equally likely tickets reproduce an entire collection of random walks? Toss a fair coin for each step. Go left or right accordingly. Record a 1 every time the walker is home after an even step and a 0 otherwise. Each ticket shows one history per walker. Allow repeated tickets. Every question about the histories must have the same probability on a uniform draw as in the original experiment.

**The surprise.** Asking only whether all walkers end at home forces exactly the same minimum deck size as reproducing every history. That single probability need not tell us what the other events are. Its reduced denominator tells us how many tickets are necessary, and an exact deck of that size always exists.

For walks of $2n_i$ steps let $s_2(n)$ count the ones in binary $n$. The minimum is

$$M=2^{\sum_i (2n_i-s_2(n_i))}.$$

An exact deck of size $m$ exists precisely for positive multiples of $M$. The [proof](lean/ReturnExact.lean) builds one by dividing the number of copies of each history by $2^{\sum_i s_2(n_i)}$. The [route construction](lean/ReturnRoute.lean) proves that every pattern of the prescribed lengths occurs. The [paper](FiniteRecords.pdf#page=108) gives the algorithm with its Lean definitions on page 108. The [illustrated guide](FiniteRecords.pdf#page=119) on pages 119–123 explains the deck, proof, fair coins, network and comparison.

**Try four tosses.** The four histories `00`, `01`, `10` and `11` occur on 6, 2, 4 and 4 paths. Print 3, 1, 2 and 2 copies. Exactly three of the eight tickets finish at home. Combining a six-step walk with a four-step walk takes 128 tickets for 1,024 paths. The chance that both end at home is $15/128$.

```sh
python3 checks/Returns107.py 4 --table
python3 checks/Returns107.py 6 4 --rule
python3 checks/Returns107.py --check
```

[Returns107.py](checks/Returns107.py) uses Python 3.10+ with no additional packages. The arguments are actual numbers of steps. For long walks `--bits-only` gives the exponent without constructing a deck. Full enumeration takes exponential space.

**Can a shortcut save tosses?** A sampler may stop early after seeing the previous coin flips. The [decision-tree proof](lean/CoinTrees107.lean) shows that the least worst-case number of fair flips is $\sum_i(2n_i-s_2(n_i))$ for either task. Generating the histories of the six- and four-step walks and answering just the final yes/no question each require seven flips in the worst case. The [illustration](FiniteRecords.pdf#page=121) shows an early answer after one flip.

**Record 107 from a single bit.** Suppose the task is just to match the probability that every walk ends at home. Let $E$ be the smallest mean number of fair tosses among all finite decision trees that do this exactly. For any such experiment the optimum is $E=2-2/M$. The six- and four-step example takes $127/64$ tosses on average. For the walks defining record 107 we therefore have

$$A_{107}=\frac{2}{2-E}.$$

The exact value of $E$ uniquely determines the integer. Rounding $E$ to two loses the entire difference. In the [companion proof](lean/CoinTrees107.lean), `ReturnLaw.Fair.identifies107` expresses this with integer products and `bestDepth` proves that every optimal tree has minimum worst-case depth. The program's `--rule` option prints a rule attaining both minima on a small example.

**Where does the size come from?** The [isolated definition](Number107.lean) assigns one walk to each output wire in a finite typed network. A natural output $n$ gives $2n$ steps. Every other output gives zero steps. Each of 769 gates takes every ordered quadruple of wires, retaining the old wires as well. [Lean checks](lean/ClockCount.lean) that $w_0=3881$ and $w_{h+1}=w_h+769w_h^4$. At just one layer there are 174,462,025,678,253,130 wires. Let $P(h)$ be the minimum deck size at depth $h$. Then $A_{107}=P(P(2^{64}))$. The network uses classical choice. The general size proof is symbolic.

**How much larger is it?** Set $a=A_{106}$ and $T=A_1+\cdots+A_{106}$. In the construction of 106, replace 32 type expansions and $2^{32}$ instruction slots by $b$ expansions and $2^b$ slots. Keep the simulation rules unchanged and call the result $U_b$. With $S=\sum_{b=0}^{2^a}U_b$, Lean proves

$$A_{107}\ge 2^{(T+S)10^{2^S}},\qquad 0<\frac{T+S}{A_{107}}<10^{-2^S}.$$

That gives at least $2^S$ zeros after the decimal point, even with $S$ added to the numerator. Since $U_{32}=A_{106}$, there are at least $2^{A_{106}}$ such zeros. Each such position has a unique binary label of length $S$. See `TreeColors.StrictOrder.total107`, `word107` and `labels107` in the [combined proof](lean/Standalone.lean). `rare107` shows that a **single walk** needs at least $2^{(T+S)10^{2^S}}$ tickets for its final return probability. In fact, `ReturnLaw.Fair.oneWalker` shows that every feasible size for that probability is a multiple of the displayed power of two. The [instruction translation](lean/ClockTranslation.lean) and [upper bounds on the simulations](lean/ClockPower.lean) enter only the proof of size.

**Independence.** The definition imports only `Init`. Two raw inductive declarations are shared with records 105 and 106. No earlier algorithm or record value enters the new definition. Its SHA-256 is `f91b74c9556883fa33da659a6a779ca2aa20132412970204ff1ae95ea4f1a468`.

```sh
lean --deps Number107.lean
lean -DwarningAsError=true -o Number107.olean Number107.lean
LEAN_PATH=. lean -DwarningAsError=true Examples107.lean
```

For the probability proof alone, download [WalkProof107.lean](WalkProof107.lean) and run `lean -DwarningAsError=true WalkProof107.lean`. Its 1,754 lines include the verbatim isolated number, the walk and deck theorems, the count of wires, and the two coin results. It imports only `Init`. It excludes the lower bounds that compare different records. You can verify the extraction against the archive with `python3 checks/Isolate107.py`.

[Examples107.lean](Examples107.lean) constructs small decks using a greatest common divisor. The [supplementary checks](checks/README.md) compare compiled dependencies, replay declarations and test deliberate changes.

## Record 106 · A finite universal dovetailer

[Number106.lean](Number106.lean) is the entire definition, including an executable scheduler and a reader. It imports only `Init`. [Algorithm 106](FiniteRecords.pdf#page=107) is on page 107. The [illustrated guide](FiniteRecords.pdf#page=115) on pages 115–118 explains the bits, stopping rule and size proof.

Give each binary tape machine and input a slot. Its cost is the number of states plus the number of input bits. A job with cost $c$ joins at round $c+1$. Each round gives every running job one step and stores one bit per slot. The newest row occupies the low bits. Older rows are preserved. The simulation has a mathematical stopping round at which every job below a fixed width has joined and every job among them that will ever halt has halted.

**How much larger is it?** Let $P$ be the number of jobs below the protected width and $F$ the final round. Divide the sum of all earlier records by the new record. The result is strictly positive, but the first $P F^F$ decimal places are zero. That is a different zero for **every protected machine and input paired with every possible length-$F$ word over $F$ symbols**. The word does not have to describe an actual run. Page 118 illustrates the [two-state witness](lean/DovetailTurn.lean) and the [distinct positions](lean/DovetailAssign.lean). The full list is checked in `TreeColors.StrictOrder.places106` and `TreeColors.StrictOrder.separate106`.

**How many jobs does that cover?** Put $a=A_{105}$ and $S=A_1+\cdots+A_{105}$. Starting at $a$, replace $x$ by $x\uparrow^x x$ exactly $a$ times. Call the result $y$. Let $B_0(n)$ be the first round that settles every job of cost at most $n$. Put $B_{j+1}(n)=B_j^{[n]}(n)$, applying $B_j$ to $n$ a total of $n$ times. With $D=B_y(y)$ and $X=105a\cdot10^{D+1}$, the [combined proof](lean/Standalone.lean) checks

$0 < S\cdot10^{D+1}\le X < 2^{2^X}\le A_{106}.$

The fraction $S/A_{106}$ has at least $D+1$ leading zeros after the decimal point. Even $D$ is at least the latest halting round among all jobs of cost through $a$. See `TreeColors.StrictOrder.total106` and [DovetailHorizon.lean](lean/DovetailHorizon.lean). [DovetailResults.lean](lean/DovetailResults.lean) proves the reader correct for all jobs of cost at most $X$.

**What can be computed?** For a prescribed finite round, `Dovetail.output` constructs the integer. `Dovetail.decode` takes a snapshot and an admitted job, computes the job's position without simulating other jobs, then reads its first observed halting step. It returns `none` for a job still running. At the final round that answer certifies nonhalting for every protected job. Selecting the width and stopping round uses classical mathematics. The proof supplies neither a general halting algorithm nor a printout of the final integer.

**Try the small version** with Lean 4.36.0 from the repository root.

```sh
lean --deps Number106.lean
lean -DwarningAsError=true -o Number106.olean Number106.lean
LEAN_PATH=. lean -DwarningAsError=true Examples106.lean
```

[Examples106.lean](Examples106.lean) proves that width two settles at round two, yielding 268,435,711. The job at bit 3 halts on step one. The job at bit 23 runs forever. The tests compare every address and time in each of the first three rounds with direct simulation, including 6,643 jobs in round three.

**Run one slot.** [Watch106.lean](Watch106.lean) runs all jobs for the first three rounds with no arguments. Given a round, an input and a machine, it computes only the requested slot. After compiling Number106 as above, try the two-state machine in Figure 3.

```sh
LEAN_PATH=. lean --run Watch106.lean
LEAN_PATH=. lean --run Watch106.lean 11 111 0L1 1R0 H 0R0
LEAN_PATH=. lean --run Watch106.lean 12 111 0L1 1R0 H 0R0
```

The first argument is the round. The second is the binary input. Write `''` for a blank tape. List two actions per state in state order, the first for reading zero and the second for reading one. `H` halts. For example, `0L1` writes zero, moves left and enters state one. State numbers start at zero. The viewer rejects an out-of-range destination.

On input `111` the example enters in round 6. Slot 6,990,316,408 is still zero in round 11. It becomes one in round 12 when the machine halts on step seven. The [projection proofs](checks/WatchProof.lean) show that, after admission, the computed bit and time agree with the entire snapshot for every valid job. A zero in an arbitrary snapshot only means the machine has not halted yet.

**Independence.** The compiler builds a word requesting $X$ only in the comparison proof. Neither the width nor the number definition mentions any earlier record. The combined library shares two raw inductive declarations for tagged data and labelled trees in [TaggedData.lean](lean/TaggedData.lean). It shares no earlier operations or numerical inputs with the new definition. The SHA-256 of the isolated definition is `1943089c61e1b9acf2622677d817d1bf37d6ca7963d35d5de059c935b2a1bd50`. The [record-106 checks](https://github.com/mingusb/enormous-numbers/tree/record-106/checks) compare the compiled dependencies and replay the proofs with additional type checkers.

## Record 105 · A population of colliding functions

[Number105.lean](Number105.lean) stands on its own. Its only import is `Init`. It contains the original eight sections. In this edition the combined source places the two inductive declarations in [TaggedData.lean](lean/TaggedData.lean). The isolated file keeps their original locations and matches the hash of the previous release. It takes no previous number, growth rule or index as input. Two particles start each experiment. A pulse keeps the population and produces one new particle for every ordered pair in every one of 262 channels. A product can itself act on other functions.

Only the comparison mentions record 104. The first experiment sums all numerical responses. The proof identifies a contribution equal to record 104 among those responses. Deleting the comparison leaves the same two experiments and the same result.

**How small is record 104 beside it?** Write $a=A_{104}$. Start at $a$. At each step, put the current number $x$ of Knuth arrows between two copies of $x$. After $a$ steps call the answer $y$. The positive fraction $a/A_{105}$ has at least $y+1$ zeros after the decimal point before its first nonzero digit.

$K(x)=x\uparrow^x x,\qquad y=K^{[a]}(a),\qquad 0<a\cdot 10^{y+1}<A_{105}.$

[The exact comparison](lean/FusionShadow.lean) is `TreeColors.hundredFifthShadow`. A stronger [decimal estimate](lean/FusionDecimal.lean) holds at every precision through `zeros105`. The [simulation](lean/FusionSimulation.lean) and [growth argument](lean/FusionTrajectory.lean) explain how to compare two independently specified numbers. Section 105 on page 106 gives the algorithm. The guide on pages 112–114 explains the proof.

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

- The theorem `TreeColors.StrictOrder.allPairs` covers all 5,671 pairs of earlier and later entries. The later value is greater, equality is impossible, and the reversed comparison is false.
- Let $T(x)$ be a tower of $x$ twos. If the current gap were 4, even $T(4)=65,536$ would fall short of the following gap. Move ahead $k$ gaps and the new gap exceeds $k$ successive applications of $T$ to the earlier gap. The same is true for the integer ratios. See `TreeColors.Acceleration.gapHeights` and `TreeColors.Acceleration.ratioHeights`. Each covers all 5,565 pairs of the 106 jumps.
- For entries $a$ and $b$ in that order, `TreeColors.Acceleration.allMargins` proves $b-a>T(a)$ and $\lfloor b/a\rfloor>T(a)$. Every new entry must satisfy the same inequalities.
- Records 82 through 91 also compare their methods on identical data. See `TreeColors.Certificate.equalStart091` and the paper's guide to the green dots.

## Independent definitions from record 92 onwards

The older sequence includes constructions that start from an earlier value. For every entry from 92 onwards, the files defining the number have their own import tree ending in Init. The comparison has access to the archive. For example, [record 92](lean/ColorKinetic.lean) counts permitted lighting patterns in a line of channels. Its [comparison](lean/KineticVictory.lean) uses a separate representation of the earlier entries. The defining modules for each record are listed in the [ledger](lean/RECORDS.md).

The current entry is `TreeColors.hundredSeventhEntry`. The [standalone proof](lean/Standalone.lean) imports only Lean's built-in library. For a machine check with the pinned Lean toolchain, run

```sh
cd lean
sha256sum --check SHA256SUMS
lean -DwarningAsError=true -o Standalone.olean Standalone.lean
LEAN_PATH=. lean -DwarningAsError=true CoinTrees107.lean
```

The separate [set-theoretic benchmark](lean/TreeColorsVictory.lean) uses a specified interpretation of [Agustín Rayo's entry](https://web.mit.edu/arayo/www/bignums.html). No record definition refers to that interpretation. For this additional comparison, run `lake update`, `lake exe cache get` and `lake build` inside `lean/`.

## The first-page comparison

The violet diamonds share the record axis with the other points. Each links to a paper about a mathematical ingredient of that record. The page header identifies the ingredient, year and reference. [Download the citation table](PaperYears.csv) for the sources. The year follows the journal issue, proceedings or chapter cited. An open diamond marks a preprint and uses the year of the cited posting. The date describes the reference. It makes no claim about priority, the age of the problem or when a Lean proof was written.

The orange squares on the logarithmic right axis show Lean source lines introduced at each record. Select a point to see its count on the corresponding page. [Download the line counts](LeanLines.csv) for the exact numbers and module assignments. They come from the verified ZIP. A line counts if it contains Lean code, including an import or a proof step. Blank and comment-only lines are excluded, and each source module counts once. The combined file, global checks, external benchmark, fair-coin companion, viewer, extracted copies and example runs are excluded. The CSV also gives physical line counts including blanks and comments. The figure identifies the largest contribution (the first in case of a tie), sums the code counts and separately reports the full length of [Standalone.lean](lean/Standalone.lean), which replaces per-file imports, adds section comments and includes the shared checks. Its physical length counts every line. Regenerating the paper writes this table in the build directory.

The [Lean proof](lean/Opening.lean) checks the two ratios in the opening display. The model names 8 with room to spare, so the starting value simplifies to $2^R$. After building the benchmark, run `lake env lean -DwarningAsError=true Opening.lean` from `lean/`. The theorem `TreeColors.ArrowRows.singleLineRatios` checks the fully expanded expression.

## Reproduce this edition

The exact checked archive is [TreeColors.zip](TreeColors.zip). The [verification report](verification.json) records its SHA-256 and the inspected axiom dependencies. The [build log](verification.log) includes both the standalone check and the modular check. The electronic paper records the matching hash. The numbered tags preserve earlier editions.

The [paper sources](paper/) use pdfLaTeX. From the repository root run `python3 paper/build.py` with Python 3.10 or later, PyMuPDF, `pdfinfo` and a TeX installation with mathpazo, algorithm, algpseudocode, TikZ and minted with its Lean 4 lexer. The TeX Live packages `algorithms` and `algorithmicx` provide the algorithm environments. Mathematical pseudocode explains the constructions. The Lean declarations are authoritative.

## Credits

Brian Mingus · Cognatory, LLC

OpenAI Codex assisted with the mathematical constructions, Lean formalizations and writing. Lean checks the formal statements. Interpretation of the mathematics and the exposition remain separate questions.
