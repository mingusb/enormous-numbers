# Garden and TREE(3)

These comparisons use Lean 4.36.0. The two files use separate builds because the original and condensed proofs share declaration names.

* [GardenNumber.lean](GardenNumber.lean) identifies the maximum for the original ordered Garden game and proves it lies below every entry numbered 92–107 in this repository, corresponding to 1–16 in *Enormous Finite Numbers in Lean*. The original game compares labels by inequality and matches children in order.
* [TreeNumber.lean](TreeNumber.lean) encodes [Friedman’s TREE(3)](https://fomarchive.ugent.be/2006-March/010279.html) with three colors, unordered siblings and injective color- and infimum-preserving maps. The formula for its maximum has quantifier rank 19 and exactly one free variable. The theorem TreeNumber.allSixteen proves that any maximum satisfying this definition is smaller than every one of the sixteen entries. Existence of the maximum follows from the finite form of Kruskal’s theorem and is the external mathematical input to this comparison.

## Check the comparisons

Run from the repository root. For Garden, first build the original combined source if it is not already compiled.

    (cd lean && lean -o Standalone.olean Standalone.lean)
    LEAN_PATH="$PWD/lean" lean -s 65536 comparisons/GardenNumber.lean

For TREE(3), download the [sixteen-entry proof archive](https://github.com/mingusb/enormous-numbers/releases/download/lean-sixteen-v1/Enormous-Finite-Numbers-in-Lean-Proofs.zip) and follow the full verification instructions in ESM_1/README.md, including the Mathlib step. Keep the exported MATH16 path, set ESM to the absolute path of the extracted ESM_1 directory, and run the following from the repository root.

    LEAN_PATH="$ESM/build:$MATH16" lean -s 65536 comparisons/TreeNumber.lean

Each file prints the axioms used by its comparison.
