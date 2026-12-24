# Enormous Finite Numbers in Lean

The sixteen constructions retain their original definitions. The three benchmarks, in ascending order, are TREE(3), BBB(1000) and Rayo's number R.

## Comparisons

[AllPairs.lean](Benchmarks/AllPairs.lean) contains the natural-number tests and their proof terms. [AllPairs.csv](Benchmarks/AllPairs.csv) lists every unordered pair once, with each inequality written in its tested direction. The file [AllPairs.txt](Benchmarks/AllPairs.txt) records Lean's statements and axiom checks.

* All 120 pairs among A₁ through A₁₆ have checked proofs.
* All 48 comparisons of those integers with the three benchmarks have checked proofs. In particular, PairwiseNumbers.a1_r proves A 1 > R and PairwiseNumbers.bit_a1_r verifies that this Boolean test is true.
* All three pairs of benchmarks have checked proofs. PairwiseNumbers.allTrue proves that all 171 comparisons return true. The proof of BBB(1000) > TREE(3) is in TreeRun.lean.

## Lean line counts

[ImplementationLines.csv](ImplementationLines.csv) gives the 19 totals in the order of the two tables. [SourceRanges.csv](SourceRanges.csv) gives the files and inclusive, one-based line ranges for each total. To verify both tables from the extracted sources, run `python3 count_lines.py` in this directory.

Each implementation includes its dedicated proofs. The counts include physical lines of source, including comments, whitespace and explicit data tables. No line is counted twice. A range begins at the section heading when a module covers two constructions. The TREE(3) count includes the tree search implementation. The Beeping Busy Beaver count includes the transition rules and the set representation of the machine histories. The Rayo count includes the formal language, the translation of the original definition and the symbol bound. Shared infrastructure, catalogue-wide proofs, the aggregate comparison list and external libraries are excluded.

## Reproduction

Follow [ESM_1/README.md](ESM_1/README.md) for the complete Lean 4.36.0 build with Mathlib, retaining the exported MATH16 variable. In addition to the core imports, make Mathlib.Order.WellFoundedSet, Mathlib.Order.Filter.Ultrafilter.Basic and Mathlib.Data.Fintype.Pi available from the same Mathlib revision. Then run the following commands from the directory containing ESM_1 and Benchmarks.

    (cd Benchmarks && sha256sum -c checksums.sha256)
    bash Benchmarks/verify.sh

The script compiles all 62 benchmark modules and replays each with LeanChecker. Its recorded output is in [checks.log](Benchmarks/checks.log).
