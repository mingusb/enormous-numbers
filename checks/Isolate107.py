"""Extract the probability proof for record 107 from the release.

The result imports only Init. The order comparisons still need Standalone.
Run without flags to verify that WalkProof107.lean is this exact extraction.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import re
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]

PROOFS = """
ReturnCounts ReturnCenter ReturnDigits ReturnKummer ReturnSegments ReturnPatterns
ReturnJoint ReturnCompress ReturnExact ReturnMinimum ReturnExample ReturnWalk
ReturnRoute ClockCount
""".split()


def between(text, first, stop):
    if text.count(first) != 1 or text.count(stop) != 1:
        raise ValueError("Changed declaration boundary: " + first)
    left = text.index(first)
    right = text.index(stop)
    if left >= right:
        raise ValueError("Invalid declaration order")
    return text[left:right].strip()


def extract(number, bundle):
    """Keep the exact definition and the proof bodies that use no earlier record."""
    if sha256(number).hexdigest() != "f91b74c9556883fa33da659a6a779ca2aa20132412970204ff1ae95ea4f1a468":
        raise ValueError("Use the isolated number from record 107")
    parts = [number.decode().rstrip(), "/- Exact deck size and return histories. -/"]
    for name in PROOFS:
        source = bundle[name + ".lean"].decode()
        start = re.sub(r"^(?:import \w+\s+)+", "", source)
        parts.append("/- " + name + ".lean -/\n" + start.strip())
    # Keep only the exact statements from modules that also discuss growth.
    rare = between(bundle["ClockRare.lean"].decode(), "def bank :=",
                   "attribute [local irreducible] hundredSeventhEntry")
    parts.append("namespace ReturnLaw.Transfer\nopen Clock TreeColors\nnoncomputable section\n\n"
                 + rare + "\n\nend\nend ReturnLaw.Transfer")
    victory = between(bundle["ReturnVictory.lean"].decode(), "theorem hundredSeventhMinimum :",
                      "theorem hundredSeventhOneWalk ")
    parts.append("namespace TreeColors\nopen ReturnLaw ReturnLaw.Transfer\n\n"
                 + victory + "\n\nend TreeColors")
    coin = bundle["CoinTrees107.lean"].decode()
    first = between(coin, "inductive Tree ", "set_option maxRecDepth 8192")
    second = between(coin, "/-- An actual tree", "#print axioms ReturnLaw.Fair.enoughCoins")
    parts.append("/- CoinTrees107.lean -/\nnamespace ReturnLaw.Fair\n\n" + first + "\n\n" + second)
    roots = ["ReturnLaw." + x for x in (
        "recordsWalk atEnd exactSupport exactCenter multiplicity finalSharp represents complete "
        "oneQuestion optimum leastPrice examplePair Clock.numberOfWalks Clock.oneLayer "
        "Transfer.exactSize").split()]
    roots.append("TreeColors.hundredSeventhMinimum")
    roots.extend(x for x in re.findall(r"^#print axioms (\S+)$", coin, re.M)
                 if x.rsplit(".", 1)[1] not in {"oneWalker", "fullExperiment", "openingBound"})
    parts.append("\n".join("#print axioms " + root for root in roots))
    text = "\n\n".join(parts) + "\n"
    if (re.findall(r"^import (\S+)$", text, re.M) != ["Init"]
            or re.search(r"hundred(?:Fifth|Sixth)Entry|StrictOrder|Dovetail\.", text)):
        raise ValueError("Unexpected dependency in WalkProof107.lean")
    return text.encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also check the extraction with the external checkers")
    args = parser.parse_args()
    with ZipFile(ROOT / "TreeColors.zip") as z:
        bundle = {k: z.read(k) for k in z.namelist() if k.endswith(".lean")}
    data = extract((ROOT / "Number107.lean").read_bytes(), bundle)
    if data != (ROOT / "WalkProof107.lean").read_bytes():
        raise ValueError("File differs from the extracted proof")
    print(f"Matched {len(data.splitlines()):,} lines. SHA-256 {sha256(data).hexdigest()}", flush=True)
    if args.replay:
        import Replay107 as replay
        with tempfile.TemporaryDirectory(prefix="walk-proof-") as temp:
            work = Path(temp)
            module = "WalkProof107"
            (work / (module + ".lean")).write_bytes(data)
            replay.compile_module(work, module)
            for checker in ("leanchecker", replay.L4L):
                print(Path(checker).name, module, flush=True)
                replay.run(work, [checker, module])
            replay.external(work, module)


if __name__ == "__main__":
    main()
