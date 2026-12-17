# 5 finite records

The names below belong to the `TreeColors` namespace. Every strict comparison is checked between the two specified natural numbers. All quoted arrow counts are lower bounds. No entry is claimed to be the largest possible natural number.

| Record | Construction | Natural number | Strict comparison |
|---|---|---|---|
| 1 | First appearances of tree colors | `entry` | [External benchmark](README.md#first-appearances) |
| 2 | Diagonal jumps | `secondEntry` | `secondWins` |
| 3 | Church numerals at increasing types | `thirdEntry` | `thirdWins` |
| 4 | A growing box of vectors | `fourthEntry` | `fourthWins` |
| 5 | Words with gaps | `fifthEntry` | `fifthWins` |

The first three constructions are described in [README.md](README.md).

## 4. A growing box of vectors

Let n be the third entry. On turn i, starting at zero, write a vector of n natural numbers. Each coordinate is at most n + i. No earlier vector may be at most a later one in every coordinate. The record is the maximum possible number of turns.

An infinite play would have an increasing pair by Dickson’s lemma. Each turn has finitely many choices, so the compactness proof gives a uniform finite maximum. The lower bound uses a descending coordinate to separate blocks. Each block starts with the larger budget earned by all earlier blocks. In particular the length exceeds n ↑^(n−2) n, with n−2 Knuth arrows.

Lean verifies `thirdEntry < fourthEntry` by `fourthWins`. The proof bundle includes `ColorCompact.lean`, `ColorVectors.lean`, `ColorVectorScale.lean`.

## 5. Words with gaps

Start with the fourth record n. At turn i choose any word of length at most n + i in the letters 0 through n + i. A word fits another if you can delete letters from the second, then lower its remaining letters, to obtain the first. No earlier word may fit a later word. Maximize the number of turns.

A minimal bad sequence would have well-behaved tails. Extracting a nondecreasing sequence of first letters then forces a matching pair of whole words. This proves Higman’s lemma directly. Even at a common starting budget the word game outlasts the vector game. Play an optimal vector sequence, then start another at one smaller dimension using the entire accumulated budget. Continue down to the empty word. The Lean proof bounds the score from below by the sum of all these block lengths.

Lean verifies `fourthEntry < fifthEntry` by `fifthWins`. The proof bundle includes `ColorMinimal.lean`, `ColorHigman.lean`, `ColorWords.lean`.
