set -euo pipefail
cd "$(dirname "$0")"
: "${MATH16:?Use the Lean paths specified in ESM_1/README.md}"
: "${ESM_BUILD:=$PWD/../ESM_1/build}"
test -f "$ESM_BUILD/Naming.olean"
export LEAN_PATH="$PWD:$ESM_BUILD:$MATH16"
check() {
    lean -s 65536 -o "$1.olean" "$1.lean" >"$1.check" 2>&1 || { cat "$1.check"; return 1; }
    if grep -E 'sorryAx|declaration uses .sorry.|error:' "$1.check"; then return 1; fi
    leanchecker "$1"
    cat "$1.check"
    echo "Checked $1"
}
( check CitedMachines && check TreeTape && check FinalPair && check TreeControl ) &
p1=$!
( check TreeNumber ) &
p2=$!
( check RankRayoModel && check RayoBound && check Duel && check DuelSource ) &
p3=$!
wait "$p1"; wait "$p2"; wait "$p3"
(
check TreeFlow
check TreeShift
check TreeDispatch
check TreeSeek
check TreeAccess
check TreeCursor
check TreeCopy
check TreeTransfer
check TreeState
check TreeRegister
check TreeCell
check TreeAddress
check TreeTests
check TreeWrite
check TreeMeet
check TreeBump
check TreeCount
check TreeSweep
check TreeEnumeration
check TreeLayout
check TreeTests2
check TreeCheck
check TreePass
check TreeMaps
check TreeMapInit
check TreePairs
check TreeTrial
check TreeFillOps
check TreeInitialize
check TreeBegin
) &
p4=$!
check BenchmarkOrder
check BeepName
check Cited
check SetSyntax
check SetTrace
check SetTables
check SetMoves
check SetCoding
check SourceChecks

check TreeSplit
check TreeGlue
check TreeKruskal
check TreeCompact
check TreeLanguage
check TreeMaximum
wait "$p4"
check TreeIndexed
check TreeEmbedding
check TreeDecode
check TreeOrder
check TreeParents
check TreePacking
check TreeRun
check AllPairs
