# Finite numbers in pure Lean

The entries are natural numbers defined in Lean 4.36.0. All number definitions and the comparisons between them use only Lean's built-in library. Their proofs are symbolic. The game allows arbitrary well-founded trees with small branching, so there is no claim that a computer can evaluate the entries.

| Entry | Lean name | Verified comparison |
|---|---|---|
| $N$ | `TreeColors.entry` | $N\ge 2^R>R$ for the specified model |
| $M$ | `TreeColors.secondEntry` | $M>N\uparrow^{N}N$ |
| $P$ | `TreeColors.thirdEntry` | $P>M\uparrow^{M}M$ |

Here $a\uparrow^k b$ means $k$ Knuth arrows. One arrow gives exponentiation, two give a power tower, and each new arrow repeats the preceding operation. These arrows measure the growth of the entries. See [RECORDS.md](RECORDS.md) for the full sequence of records, their constructions and the names of the checked theorems.

## Record 105

[ColorCoagulation.lean](ColorCoagulation.lean) defines `TreeColors.hundredFifthEntry` by two population experiments. Its eight source modules have exactly one outside import, Lean's built-in `Init`. In particular, there is no input from record 104. Each of the 262 channels acts on every ordered pair of particles, including self-pairs. [FusionCounts.lean](FusionCounts.lean) proves the counts after one and two pulses.

The first reference to record 104 in the proof appears in [FusionBranch.lean](FusionBranch.lean). The comparison reconstructs its operations inside the population. [FusionSimulation.lean](FusionSimulation.lean) proves a budget of 3,200 pulses suffices to obtain the old number as a sample. [FusionTrajectory.lean](FusionTrajectory.lean) shows that successive populations dominate entire paths of adaptively chosen growth rules.

Write $a=A_{104}$, $K(x)=x\uparrow^x x$ and $y=K^{[a]}(a)$, where brackets denote iteration. [FusionShadow.lean](FusionShadow.lean) proves

$0<a\cdot 10^{y+1}<A_{105}.$

The positive fraction $a/A_{105}$ therefore starts with at least $y+1$ zeros after the decimal point. See `hundredFifthShadow` for the natural-number statement with the truncation checked directly. [FusionDecimal.lean](FusionDecimal.lean) gives a stronger bound. [FusionVictory.lean](FusionVictory.lean) proves the growth and rank comparisons used in the complete sequence.

## Record 104

The number `TreeColors.hundredFourthEntry` is defined in [ColorCanopy.lean](ColorCanopy.lean). Its twelve defining modules import only one another and Lean's built-in library. The comparison with the other entries is separate.

Let $a$ be record 103 and $K(x)=x\uparrow^{x}x$ in Knuth notation. Starting with $a$, replace the current value $x$ by $K(x)$ exactly $a$ times. Call the result $y$. Theorem `hundredFourthArrowMargins` in [CanopyMargin.lean](CanopyMargin.lean) shows that the gap from record 103 to 104 and their integer ratio each exceed $2^y$. [CanopyDistance.lean](CanopyDistance.lean) checks a stronger bound in which the rule itself changes. [CanopyVictory.lean](CanopyVictory.lean) connects the construction to the full sequence.

The trees can have infinitely many branches. Each traversal visits a finite initial segment chosen by its first child and only descends to proper subtrees. The definitions use classical tests of accessibility. They specify an exact natural number without providing an executable algorithm for its decimal digits.

## Independent constructions

Records 1 through 91 are the historical sequence. Some of those definitions draw directly on their predecessors. Starting with 92, each definition has its own import tree ending in Init. A separate theorem compares the resulting natural number with the archive. See the defining modules in [RECORDS.md](RECORDS.md).

For example, the four modules defining record 92 are `KineticWires`, `KineticFields`, `KineticLine` and `ColorKinetic`. They define an exclusion process with feedback. A different group of files builds a representation of the previous constructions and bounds its cost. The final comparison in `KineticVictory` imports both sides.

## Growing gaps

For every earlier value $a$ and later value $b$, Lean checks $b-a>2^a$ and $\lfloor b/a\rfloor>2^a$. If $g$ and $h$ are any two consecutive-record gaps with $g$ occurring earlier, then $h>2^g>g$. The same statement holds for the integer ratios. These are exact comparisons of natural numbers.

In the `TreeColors.Acceleration` namespace, `allMargins` checks the entries, `allGaps` checks all pairs of gaps, and `allRatios` checks all pairs of ratios. The statements `increasingGaps` and `increasingRatios` give ordinary strict growth directly.

## First appearances

Mark a tuple of trees with a color recording which trees match and which appear directly under others. Ignore the order and multiplicity of branches. A move adds any tree to the tuple. At each round the new color records the original comparisons and the set of colors reachable in one move. Every fixed depth has a finite palette.

Start at the staircase with no branches. Staircase $n$ has one branch to each earlier staircase. With $d$ moves available, write a one at binary position $n$ exactly when staircase $n$ has a color that has never appeared earlier. This integer is $f(d)$. For example, first appearances at positions 0, 1 and 4 alone would give 19. Since there are finitely many colors, there are finitely many ones. Set $D=2^{512}$ and $N=f(D)$.

For the external comparison, $R$ is the existing formalization of [Rayo's winning entry](https://web.mit.edu/arayo/www/bignums.html) using Mathlib's ZFSet at universe level zero. In this model the game can range over trees representing every set. Matching colors preserve every set formula with enough moves left. One extra move can point to the preceding staircase. If a formula uniquely specifies $n$, this forces a new color at $n+1$. Taking the greatest value named in fewer than a googol symbols proves that bit $R$ is set. This proves the comparison in that model. It makes no claim that every interpretation gives the same $R$ or that there is a largest conceivable integer.

## Diagonal and type jumps

Let $T$ transform growth functions. The jump of $T$ acts on a function $g$ and an input $n$ by applying $T$ to $g$ exactly $g(n)$ times, obtaining $h$, then returning $h(h(n))$. The initial transformation repeats a numeric function $n+2$ times starting at $n$. Applying the jump $g(n)$ times to this transformation gives the operator used at $n$. Write $\Delta(g)$ for the resulting function. Then $M=\Delta(f)(D)$. The theorem `dominatesLevels` proves eventual dominance over every fixed stage and fixed iteration count.

The third construction moves up a hierarchy of types. Level zero consists of functions from naturals to naturals. Each next level consists of functions on the preceding level. Church numerals at successive types act on each other, with a precise effect proved in `controllerCount`. Start with $\Delta(f)$ and apply $\Delta$ an additional $s_M$ times before evaluating at $D$, where $s_0=M$ and $s_{k+1}=M^{s_k}$. The count is a tower of $M+1$ copies of $M$. The result is $P$.

## Check the files

Run `lean -DwarningAsError=true Standalone.lean` with Lean 4.36.0 for all entries and all comparisons between them. This file combines the proof sources. It needs no Mathlib or other checkout.

For the extra comparison with $R$, unpack `TreeColors.zip` and run `lake update`, `lake exe cache get` and `lake build` there. The lakefile pins Mathlib. The bundle retains the existing benchmark declarations, excluding unrelated project imports and a result about puzzle rows. `Check.lean` displays the statements and prints their axiom dependencies. The two modes can be checked independently.

The study's `tree-colors/assemble.py` stages the bundle from the original `proof` directory, the `tree-colors/entries` modules and `records.json`. The study's `tree-colors/verify.py` publishes the standalone file and bundle locally after checking a fresh build on the existing Azure worker. The history directory preserves the bundles by record number. The mathematical constructions are independent of the optional set-theoretic benchmark.
