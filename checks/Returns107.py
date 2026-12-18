"""Exact small decks for record 107. Only Python 3.10+ is needed.

Inputs are physical step counts. Examples
    python3 checks/Returns107.py 4 --table
    python3 checks/Returns107.py 6 4 --rule
    python3 checks/Returns107.py --check
Use --bits-only for long walks. Full tables grow exponentially.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd, prod


def walks(steps):
    """Accumulate paths by signed position and observed history."""
    state = Counter({(0, ""): 1})
    for time in range(1, steps + 1):
        after = Counter()
        for (x, past), mass in state.items():
            for y in (x - 1, x + 1):
                bit = "" if time % 2 else "1" if y == 0 else "0"
                after[y, past + bit] += mass
        state = after
    law = Counter()
    for (_, past), mass in state.items():
        law[past] += mass
    return law


def outcomes(steps):
    """Independent product. Repeated lengths denote distinct walkers."""
    joint = {(): 1}
    for length in steps:
        p = walks(length)
        joint = {old + (row,): x * y for old, x in joint.items() for row, y in p.items()}
    return joint


def verify(steps):
    counts = outcomes(steps)
    common = gcd(*counts.values())
    tickets = {row: count // common for row, count in counts.items()}
    n, m = sum(counts.values()), sum(tickets.values())
    a = sum(count for row, count in counts.items() if all(not s.endswith("0") for s in row))
    b = sum(count for row, count in tickets.items() if all(not s.endswith("0") for s in row))
    if (n != 2**sum(steps) or len(counts) != 2**(sum(steps) // 2)
            or a != prod(comb(s, s // 2) for s in steps)
            or a * m != b * n or gcd(b, m) != 1
            or m != 2**bits(steps)
            or any(counts[t] * m != k * n for t, k in tickets.items())):
        raise ArithmeticError(f"Failed at step counts {steps}")
    return counts, tickets, (n, a, m, b)


def bits(steps):
    return sum(s - (s // 2).bit_count() for s in steps)


def direct(steps):
    """Visit each sequence directly, without combining partial walks."""
    law = Counter()
    for path in product((-1, 1), repeat=sum(steps)):
        i = 0
        ticket = []
        for n in steps:
            start = i
            i += n
            ticket.append("".join("1" if sum(path[start:j]) == 0 else "0"
                                  for j in range(start + 2, i + 1, 2)))
        law[tuple(ticket)] += 1
    return law


def stopping_rule(yes, size):
    """A leaf records the flips at which a sampler can stop and its answer.

    Split the sorted deck in half at every toss. At most one pile has both
    answers. Use T to select the earlier half and H for the later half.
    """
    if size < 1 or size & (size - 1) or not 0 <= yes <= size:
        raise ValueError("expected a power of two and a valid yes count")
    prefix = ""
    while 0 < yes < size:
        size //= 2
        if yes <= size:
            yield prefix + "H", False
            prefix += "T"
        else:
            yield prefix + "T", True
            yes -= size
            prefix += "H"
    yield prefix, yes == size


def rule_stats(yes, size):
    if gcd(yes, size) != 1:
        raise ValueError("reduce the probability before building a rule")
    leaves = list(stopping_rule(yes, size))
    weights = [Fraction(1, 2**len(w)) for w, _ in leaves]
    mean = sum(len(w)*p for (w, _), p in zip(leaves, weights))
    probability = sum(p for (_, y), p in zip(leaves, weights) if y)
    if (sum(weights) != 1 or probability != Fraction(yes, size)
            or len(leaves[-1][0]) != size.bit_length() - 1
            or mean != 2 - Fraction(2, size)):
        raise ArithmeticError("Wrong stopping rule for the reduced fraction")
    return leaves, mean


def tree_check():
    """For each height through four, try every Boolean answer table.

    For a fixed assignment the least work comes from stopping at the
    first prefix whose completions all agree. Count reads over all tapes.
    """
    def reads(mask, n):
        if mask == 0 or mask == (1 << n) - 1:
            return 0
        half = n // 2
        return n + reads(mask >> half, half) + reads(mask & ((1 << half) - 1), half)

    total = 0
    for h in range(5):
        n = 1 << h
        best = [h*n + 1] * (n+1)
        for mask in range(1 << n):
            k = mask.bit_count()
            best[k] = min(best[k], reads(mask, n))
            total += 1
        for k, v in enumerate(best):
            p = Fraction(k, n)
            _, mean = rule_stats(p.numerator, p.denominator)
            if Fraction(v, n) != mean:
                raise ArithmeticError(f"Non-optimal rule at {p}, height {h}")
    print(f"Checked {total:,} Boolean answer tables at heights 0 through 4. All minima matched.")


def check():
    cases = [s for k in range(5) for s in product(range(0, 13, 2), repeat=k) if sum(s) <= 12]
    cases.extend([(14,), (16,), (14, 2), (6, 6, 4), (8, 8)])
    sequences = histories = 0
    for steps in cases:
        counts, tickets, (n, _, size, yes) = verify(steps)
        if counts != direct(steps):
            raise ArithmeticError(f"Enumeration disagrees for {steps}")
        rule_stats(yes, size)
        sequences += n
        histories += len(tickets)
    if verify((6, 4))[2] != (1024, 120, 128, 15):
        raise ArithmeticError("Six-step and four-step example")
    if verify((4,))[1] != {("00",): 3, ("01",): 1, ("10",): 2, ("11",): 2}:
        raise ArithmeticError("Four-step example")
    print(f"Passed {len(cases):,} experiments, {sequences:,} paths, {histories:,} history counts.")


def main():
    parser = ArgumentParser(description="Compute the smallest equally weighted deck for even walks.")
    parser.add_argument("steps", type=int, nargs="*", help="step count of each walk, e.g. 6 4")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--rule", action="store_true", help="show the optimal stopping rule for the final question")
    mode.add_argument("--table", action="store_true", help="show the number of tickets per history")
    mode.add_argument("--bits-only", action="store_true", help="give log2(deck size) from the formula")
    mode.add_argument("--check", action="store_true", help="verify a suite by two independent enumerations")
    args = parser.parse_args()
    if args.check:
        if args.steps:
            parser.error("--check runs its own fixed examples")
        check()
        tree_check()
        return
    steps = args.steps or [6, 4]
    if any(n < 0 or n % 2 for n in steps):
        parser.error("each physical step count must be even and nonnegative")
    if args.bits_only:
        print(f"The minimum deck size is 2^{bits(steps)}.")
        return
    counts, tickets, (n, a, m, b) = verify(steps)
    print("Steps per walker", *steps)
    print(f"{n:,} equally likely paths produce {len(counts):,} distinct tickets.")
    print(f"All walkers finish at home on {a:,}/{n:,} paths, or {Fraction(a, n)}.")
    print(f"The minimum deck has {m:,} tickets, including {b:,} ending at home.")
    if args.rule:
        leaves, mean = rule_stats(b, m)
        print("Do all walks finish at home? T = tails, H = heads.")
        for prefix, answer in leaves:
            print(f"{prefix or '(no tosses)':<12} {'yes' if answer else 'no':3}   {Fraction(1, 2**len(prefix))}")
        print(f"Minimum worst case: {bits(steps)} tosses. Minimum mean: {mean} tosses.")
    if args.table:
        print("Histories     Paths   Tickets")
        for t in sorted(tickets):
            text = " ".join(w or "-" for w in t)
            print(f"{text:<12} {counts[t]:>6} {tickets[t]:>9}")


if __name__ == "__main__":
    main()
