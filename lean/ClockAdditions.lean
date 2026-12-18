import ClockRecursions

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

namespace Chart

theorem app0_10 : feedGate.{16,0,10} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,10}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app11_11 : feedGate.{16,11,11} ∈ palette.gates :=
  socket (r:=row.{11}) (l:=trio.{11,11}) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_11 : feedGate.{16,1,11} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,11}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_11 : feedGate.{16,2,11} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,11}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem lam0_1 : fnGate.{16,0,1} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,1}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam1_11 : fnGate.{16,1,11} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,11}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam1_2 : fnGate.{16,1,2} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,2}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem pi11_10 : prodGate.{16,11,10} ∈ palette.gates :=
  socket (r:=row.{11}) (l:=trio.{11,10}) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_11 : prodGate.{16,1,11} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,11}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_10 : prodGate.{16,2,10} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,10}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem l0_0_14 : Known.{16,2} palette (@List.map.{0,0}) 0 :=
  Known.ofSeed.{16,2} (double (r:=group.{0}) (l:=binaryBasis.{0,0}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l0_0_15 : Known.{16,2} palette (@List.flatMap.{0,0}) 0 :=
  Known.ofSeed.{16,2} (double (r:=group.{0}) (l:=binaryBasis.{0,0}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l0_0_16 : Known.{16,2} palette (@List.foldl.{0,0}) 0 :=
  Known.ofSeed.{16,2} (double (r:=group.{0}) (l:=binaryBasis.{0,0}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l0_9_14 : Known.{16,11} palette (@List.map.{0,9}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{0}) (l:=binaryBasis.{0,9}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l0_9_15 : Known.{16,11} palette (@List.flatMap.{0,9}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{0}) (l:=binaryBasis.{0,9}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l0_9_16 : Known.{16,11} palette (@List.foldl.{0,9}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{0}) (l:=binaryBasis.{0,9}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l11_0 : Known.{16,11} palette (@List.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l11_1 : Known.{16,11} palette (@List.nil.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l11_10 : Known.{16,11} palette (@List.drop.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l11_11 : Known.{16,11} palette (@List.take.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l11_2 : Known.{16,11} palette (@List.cons.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l11_21 : Known.{16,11} palette (@Exists.{10}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=21) rfl))

theorem l11_22 : Known.{16,11} palette (@Classical.choose.{10}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=22) rfl))

theorem l11_23 : Known.{16,11} palette (@ite.{10}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=23) rfl))

theorem l11_29 : Known.{16,11} palette (@Nat.rec.{10}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=29) rfl))

theorem l11_3 : Known.{16,11} palette (@List.append.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l11_4 : Known.{16,11} palette (@List.length.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l11_5 : Known.{16,11} palette (@List.headD.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=5) rfl))

theorem l11_6 : Known.{16,11} palette (@List.tail.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=6) rfl))

theorem l11_7 : Known.{16,11} palette (@List.flatten.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l11_8 : Known.{16,11} palette (@List.reverse.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=8) rfl))

theorem l11_9 : Known.{16,11} palette (@List.replicate.{9}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=9) rfl))

theorem l2_10 : Known.{16,2} palette (@List.drop.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l2_11 : Known.{16,2} palette (@List.take.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l2_19 : Known.{16,2} palette (@Eq.{1}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l2_21 : Known.{16,2} palette (@Exists.{1}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=21) rfl))

theorem l2_22 : Known.{16,2} palette (@Classical.choose.{1}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=22) rfl))

theorem l2_23 : Known.{16,2} palette (@ite.{1}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=23) rfl))

theorem l2_24 : Known.{16,2} palette (@dite.{1}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l2_29 : Known.{16,2} palette (@Nat.rec.{1}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=29) rfl))

theorem l2_3 : Known.{16,2} palette (@List.append.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l2_4 : Known.{16,2} palette (@List.length.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l2_5 : Known.{16,2} palette (@List.headD.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=5) rfl))

theorem l2_6 : Known.{16,2} palette (@List.tail.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=6) rfl))

theorem l2_7 : Known.{16,2} palette (@List.flatten.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l2_8 : Known.{16,2} palette (@List.reverse.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=8) rfl))

theorem l2_9 : Known.{16,2} palette (@List.replicate.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=9) rfl))

theorem l9_0_14 : Known.{16,11} palette (@List.map.{9,0}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{9}) (l:=binaryBasis.{9,0}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l9_0_15 : Known.{16,11} palette (@List.flatMap.{9,0}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{9}) (l:=binaryBasis.{9,0}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l9_0_16 : Known.{16,11} palette (@List.foldl.{9,0}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{9}) (l:=binaryBasis.{9,0}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l9_8_10 : Known.{16,11} palette (@Sigma.{9,8}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{9}) (l:=binaryBasis.{9,8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l9_9_14 : Known.{16,11} palette (@List.map.{9,9}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{9}) (l:=binaryBasis.{9,9}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l9_9_15 : Known.{16,11} palette (@List.flatMap.{9,9}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{9}) (l:=binaryBasis.{9,9}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l9_9_16 : Known.{16,11} palette (@List.foldl.{9,9}) 0 :=
  Known.ofSeed.{16,11} (double (r:=group.{9}) (l:=binaryBasis.{9,9}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=16) rfl))

end Chart

end
end ReturnLaw.Clock
