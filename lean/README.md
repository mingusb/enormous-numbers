# Finite numbers in pure Lean

The entries are natural numbers defined in Lean 4.36.0. All number definitions and the comparisons between them use only Lean's built-in library. Their proofs are symbolic. The game allows arbitrary well-founded trees with small branching, so there is no claim that a computer can evaluate the entries.

| Entry | Lean name | Verified comparison |
|---|---|---|
| $N$ | `TreeColors.entry` | $N\ge 2^R>R$ for the specified model |
| $M$ | `TreeColors.secondEntry` | $M>N\uparrow^{N}N$ |
| $P$ | `TreeColors.thirdEntry` | $P>M\uparrow^{M}M$ |

Here $a\uparrow^k b$ means $k$ Knuth arrows. One arrow gives exponentiation, two give a power tower, and each new arrow repeats the preceding operation. These arrows measure the growth of the entries. See [RECORDS.md](RECORDS.md) for the full sequence of records, their constructions and the names of the checked theorems.

## Record 107

[The price of remembering every return](ColorReturnLaw.lean) is an exact sampling problem. Flip a fair coin for each step of a walk on the integers. Move left on tails and right on heads. A ticket records whether each walker is back at zero after each pair of steps. No walker can get home at an odd time. Different walks use independent coins.

How few equally likely tickets reproduce the probability of every possible event in these histories? [ReturnMinimum.lean](ReturnMinimum.lean) proves that matching just the chance that every walk ends at zero requires exactly the same minimum. For walks of lengths $2n_i$ the number is

$2^{\sum_i(2n_i-s_2(n_i))},$

where $s_2(n)$ counts the ones in the binary expansion of $n$. For walks of six and four steps there are 1,024 toss sequences. The event that both end at zero occurs 120 times. Its probability reduces to $15/128$. A [constructive sampler](ReturnCompress.lean) packs every return history into [exactly 128 tickets](ReturnExample.lean), counting duplicates.

Four-input gates generate the walk lengths. At each layer keep the earlier wires and add every ordered wiring of four earlier wires into a gate. Each occurrence of a wire gives a walk of twice its natural output. Other outputs give zero steps. Start at depth $2^{64}$ and use the minimum ticket count as the depth for a second experiment. The second minimum is $A_{107}$. The network uses classical choice. The definition depends on no earlier record.

For comparison let $a=A_{106}$. Rerun 106 at **every** setting $b$ from zero through $2^a$, replacing 32 in both the type depth and the exponent of the program length. Write $S$ for the sum of those outputs and $T$ for the sum of the first 106 entries. The complete proof gives

$2^{(T+S)10^{2^S}}\le A_{107}.$

The first $2^S$ digits after the decimal point in $(T+S)/A_{107}$ are zero. Even a [single walk](ClockRare.lean) from the second network needs more than $(T+S)10^{2^S}$ equally likely tickets to match its final return probability. See the checks named **StrictOrder.total107** and **StrictOrder.rare107** in [Standalone.lean](Standalone.lean).

The [fair-coin companion](CoinTrees107.lean) imports the standalone proof. A binary decision tree can stop as soon as it knows its answer. In the worst case, reproducing all histories and matching just the chance of finishing at home each need exactly $\sum_i(2n_i-s_2(n_i))$ fair tosses. Even for the final yes/no question about a particular single walk, every admissible deck size is divisible by $2^{(T+S)10^{2^S}}$. See `ReturnLaw.Fair.bitPrice` and `ReturnLaw.Fair.oneWalker`.

The companion also determines the least average cost of answering just that question. With $M$ tickets it is $2-2/M$ fair tosses. A tree with a single continuing branch at each level attains it. Any tree with extra depth has a strictly larger average. For the experiment defining record 107 the optimum is $2-2/A_{107}$. See `ReturnLaw.Fair.meanMinimum`, `identifies107` and `bestDepth`.

To check the companion, run `lean -DwarningAsError=true -o Standalone.olean Standalone.lean` and then `LEAN_PATH=. lean -DwarningAsError=true CoinTrees107.lean` in the unpacked archive.

## Record 106

[ColorDovetail.lean](ColorDovetail.lean) defines `TreeColors.hundredSixthEntry` as the binary history of a finite universal dovetailer. Pair every deterministic binary tape machine with every finite binary input. A pair of cost $c$ has $c$ states and input bits in total. At round $c+1$ the pair takes its first step. Every later round gives the pair one more step. A halted slot stays halted. Distinct pairs get distinct slots, even when they compute the same function.

[The scheduler](DovetailRounds.lean) and [the reader](DovetailDecoder.lean) are executable. At round two, 28 slots add 28 bits to the one-bit history. The resulting 29-bit integer is 268,435,711. The newest row occupies the low bits. Given the integer and the job, the reader computes the address by counting earlier groups, then searches the history for the first halt.

[Allocation](DovetailCapacity.lean) sums the natural answers of all length-$2^{32}$ words over one fixed, finite instruction list and adds one. This width $W$ covers every pair of cost below $W$. [The stopping rule](DovetailClose.lean) waits for the first round when these pairs have all arrived and every halting pair among them has stopped. The two rules use classical choice. Only finite snapshots are offered as computations. [The correctness theorem](DovetailResults.lean) proves that on a covered pair the final integer gives the exact first halting step, or a correct report of nonhalting. A zero outside the protected prefix makes no such promise.

For the comparison alone, put $a=A_{105}$ and apply $x\mapsto x\uparrow^x x$ to $a$ exactly $a$ times to obtain $y$. Let $B_0(n)$ be the settling round for all costs through $n$ and let $B_{j+1}(n)$ iterate $B_j$ on $n$ exactly $n$ times. Put $D=B_y(y)$ and $X=105a\cdot 10^{D+1}$. [DovetailHorizon.lean](DovetailHorizon.lean) certifies an allocation script of length 8,298 requesting $X$. Thus $X<W$ and $2^{2^X}\le A_{106}$. The theorem `TreeColors.StrictOrder.total106` in [Standalone.lean](Standalone.lean) shows that the sum of all 105 earlier numbers divided by this one has at least $D+1$ initial zero decimal places.

Here is a stronger count. Let $P$ be the number of jobs of cost below $W$ and $F$ the settling round. The sum of all earlier records divided by this one has at least $P F^F$ leading zeros after the point. Pair any protected job with any word of length $F$ over the alphabet $0,\ldots,F-1$. Each such pair receives a distinct zero. The word need not describe an actual run. See [the two-state witness](DovetailTurn.lean), [the counting argument](DovetailShift.lean), [the digit bound](DovetailPlaces.lean) and [the assignment](DovetailAssign.lean). The theorems `TreeColors.StrictOrder.places106` and `TreeColors.StrictOrder.separate106` apply these results to the actual list of records.

The two raw inductive types in [TaggedData.lean](TaggedData.lean) let the comparison discuss identical tagged values and labelled trees. All operations of the scheduler and its allocation language are defined independently of the earlier numbers. No earlier number or growth rule is an input.

## Record 105

[ColorCoagulation.lean](ColorCoagulation.lean) defines `TreeColors.hundredFifthEntry` by two population experiments. Its eight source modules and the two raw types in `TaggedData.lean` have exactly one outside import, Lean's built-in `Init`. In particular, there is no input from record 104. Each of the 262 channels acts on every ordered pair of particles, including self-pairs. [FusionCounts.lean](FusionCounts.lean) proves the counts after one and two pulses.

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
