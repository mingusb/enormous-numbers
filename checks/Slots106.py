"""A small independent check of Watch106. No full proof bundle required.

The model here stores the tape in a dictionary indexed by signed positions.
The Lean implementation uses a pair of lists. All cases have a finite budget.
"""
from itertools import product
import os
from pathlib import Path
from random import Random
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent


def slot(states, actions, word):
    cost = states + len(word)
    earlier = 0
    for size in range(cost + 1):
        for q in range(size + 1):
            if (size, q) == (cost, states):
                break
            earlier += (1 + 4*q)**(2*q) * 2**(size - q)
    table = 0
    for a in actions:
        digit = 0 if a == "H" else 1 + 4*int(a[2:]) + 2*int(a[0]) + (a[1] == "R")
        table = table*(1 + 4*states) + digit
    return earlier + (table << len(word)) + int("0" + word, 2)


def first(actions, word, steps):
    tape = dict(enumerate(word))
    head = state = 0
    for k in range(1, steps + 1):
        if not actions:
            return k
        action = actions[2*state + int(tape.get(head, "0"))]
        if action == "H":
            return k
        tape[head] = action[0]
        head += 1 if action[1] == "R" else -1
        state = int(action[2:])
    return 0  # no observed halt


def cases():
    rng = Random(46106106)
    for q in range(9):
        options = ["H"] + [f"{b}{d}{i}" for i in range(q) for b in "01" for d in "LR"]
        for k in range(128):
            row = rng.choices(options, k=2*q)
            if row and k % 2:
                row[rng.randrange(2*q)] = "H"
            word = "".join(rng.choices("01", k=rng.randrange(16)))
            yield q, row, word, rng.randrange(1, 160)
    for row in product(["H", "0L0", "0R0", "1L0", "1R0"], repeat=2):
        for word in ("", "1", "01", "11011", "0110001"):
            yield 1, row, word, 11


TEST = r'''import Watch106
open Dovetail Dovetail.Watch

def testRow (s : String) : Bool := Id.run do
  let a :: b :: args := s.splitOn " " | return false
  let some (r,p) := parse args | return false
  let some i := a.toNat? | return false
  let some x := b.toNat? | return false
  return locate p == i && (first p (r-p.cost)).getD 0 == x

#guard (include_str "observations.txt").splitOn "\n" |>.all testRow
'''


def main():
    expected = []
    halted = 0
    for q, actions, word, budget in cases():
        index = slot(q, actions, word)
        at = first(actions, word, budget)
        halted += int(at != 0)
        args = [str(index), str(at), str(q + len(word) + budget), word, *actions]
        expected.append(" ".join(args))
    if len(expected) != 1277:
        raise RuntimeError("Wrong case count")
    with TemporaryDirectory(prefix="slots106-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=".", LEAN_ABORT_ON_PANIC="1")
        shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
        for mod in ("Number106", "Watch106"):
            src = mod + ".lean"
            shutil.copyfile(ROOT / src, work / src)
            subprocess.run(["lean", "-DwarningAsError=true", "-o", mod + ".olean", src],
                           env=env, cwd=work, check=True)
        (work / "observations.txt").write_text("\n".join(expected))
        (work / "Cases.lean").write_text(TEST)
        subprocess.run(["lean", "-DwarningAsError=true", "./Cases.lean"],
                       env=env, cwd=work, check=True)
    print(f"All {len(expected):,} cases matched, {halted} with an observed halt.")


if __name__ == "__main__":
    main()
