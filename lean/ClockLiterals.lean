import ClockInputs

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

namespace Chart

theorem l0_0 : Known.{16,2} palette (Sort 0) 0 :=
  Known.ofSeed.{16,2} (basic (List.mem_of_getElem? (i:=0) rfl))

theorem l0_0_0 : Known.{16,2} palette (@ULift.{0,0}) 0 :=
  Known.ofSeed.{16,2} (double (r:=group.{0}) (l:=binaryBasis.{0,0}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l0_0_1 : Known.{16,2} palette (@ULift.up.{0,0}) 0 :=
  Known.ofSeed.{16,2} (double (r:=group.{0}) (l:=binaryBasis.{0,0}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l0_0_3 : Known.{16,2} palette (@Prod.{0,0}) 0 :=
  Known.ofSeed.{16,2} (double (r:=group.{0}) (l:=binaryBasis.{0,0}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l0_0_4 : Known.{16,2} palette (@Prod.mk.{0,0}) 0 :=
  Known.ofSeed.{16,2} (double (r:=group.{0}) (l:=binaryBasis.{0,0}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l0_0_7 : Known.{16,2} palette (@Sum.{0,0}) 0 :=
  Known.ofSeed.{16,2} (double (r:=group.{0}) (l:=binaryBasis.{0,0}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l0_1 : Known.{16,3} palette (Sort 1) 0 :=
  Known.ofSeed.{16,3} (basic (List.mem_of_getElem? (i:=1) rfl))

theorem l0_10 : Known.{16,12} palette (Sort 10) 0 :=
  Known.ofSeed.{16,12} (basic (List.mem_of_getElem? (i:=10) rfl))

theorem l0_15 : Known.{16,2} palette (Nat) 0 :=
  Known.ofSeed.{16,2} (basic (List.mem_of_getElem? (i:=15) rfl))

theorem l0_16 : Known.{16,2} palette (Bool) 0 :=
  Known.ofSeed.{16,2} (basic (List.mem_of_getElem? (i:=16) rfl))

theorem l0_17 : Known.{16,2} palette (Int) 0 :=
  Known.ofSeed.{16,2} (basic (List.mem_of_getElem? (i:=17) rfl))

theorem l0_18 : Known.{16,2} palette (Unit) 0 :=
  Known.ofSeed.{16,2} (basic (List.mem_of_getElem? (i:=18) rfl))

theorem l0_19 : Known.{16,2} palette (Empty) 0 :=
  Known.ofSeed.{16,2} (basic (List.mem_of_getElem? (i:=19) rfl))

theorem l0_2 : Known.{16,4} palette (Sort 2) 0 :=
  Known.ofSeed.{16,4} (basic (List.mem_of_getElem? (i:=2) rfl))

theorem l0_20 : Known.{16,1} palette (True) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=20) rfl))

theorem l0_21 : Known.{16,1} palette (False) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=21) rfl))

theorem l0_22 : Known.{16,1} palette (true) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=22) rfl))

theorem l0_23 : Known.{16,1} palette (false) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=23) rfl))

theorem l0_24 : Known.{16,1} palette (()) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=24) rfl))

theorem l0_25 : Known.{16,1} palette (0) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=25) rfl))

theorem l0_26 : Known.{16,1} palette (1) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=26) rfl))

theorem l0_27 : Known.{16,1} palette (2) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=27) rfl))

theorem l0_28 : Known.{16,1} palette (Nat.succ) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=28) rfl))

theorem l0_29 : Known.{16,1} palette (Nat.pred) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=29) rfl))

theorem l0_3 : Known.{16,5} palette (Sort 3) 0 :=
  Known.ofSeed.{16,5} (basic (List.mem_of_getElem? (i:=3) rfl))

theorem l0_30 : Known.{16,1} palette (Nat.add) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=30) rfl))

theorem l0_31 : Known.{16,1} palette (Nat.mul) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=31) rfl))

theorem l0_32 : Known.{16,1} palette (Nat.sub) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=32) rfl))

theorem l0_33 : Known.{16,1} palette (Nat.div) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=33) rfl))

theorem l0_34 : Known.{16,1} palette (Nat.mod) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=34) rfl))

theorem l0_35 : Known.{16,1} palette (Nat.pow) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=35) rfl))

theorem l0_36 : Known.{16,1} palette (Nat.le) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=36) rfl))

theorem l0_37 : Known.{16,1} palette (Nat.lt) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=37) rfl))

theorem l0_38 : Known.{16,1} palette ((max : Nat → Nat → Nat)) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=38) rfl))

theorem l0_39 : Known.{16,1} palette ((min : Nat → Nat → Nat)) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=39) rfl))

theorem l0_4 : Known.{16,6} palette (Sort 4) 0 :=
  Known.ofSeed.{16,6} (basic (List.mem_of_getElem? (i:=4) rfl))

theorem l0_40 : Known.{16,1} palette (List.range) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=40) rfl))

theorem l0_41 : Known.{16,1} palette ((fun l : List Nat => l.sum)) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=41) rfl))

theorem l0_42 : Known.{16,1} palette (And) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=42) rfl))

theorem l0_43 : Known.{16,1} palette (Or) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=43) rfl))

theorem l0_44 : Known.{16,1} palette (Not) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=44) rfl))

theorem l0_46 : Known.{16,2} palette (Decidable) 0 :=
  Known.ofSeed.{16,2} (basic (List.mem_of_getElem? (i:=46) rfl))

theorem l0_47 : Known.{16,1} palette (Classical.propDecidable) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=47) rfl))

theorem l0_48 : Known.{16,1} palette (@Decidable.decide) 0 :=
  Known.ofSeed.{16,1} (basic (List.mem_of_getElem? (i:=48) rfl))

theorem l0_49 : Known.{16,11} palette (Fusion.Dot) 0 :=
  Known.ofSeed.{16,11} (basic (List.mem_of_getElem? (i:=49) rfl))

theorem l0_5 : Known.{16,7} palette (Sort 5) 0 :=
  Known.ofSeed.{16,7} (basic (List.mem_of_getElem? (i:=5) rfl))

theorem l0_50 : Known.{16,10} palette (Fusion.Dot.blank) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=50) rfl))

theorem l0_51 : Known.{16,10} palette (Fusion.Dot.space) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=51) rfl))

theorem l0_52 : Known.{16,10} palette (@Fusion.Dot.point) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=52) rfl))

theorem l0_53 : Known.{16,10} palette (Fusion.Dot.pair) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=53) rfl))

theorem l0_54 : Known.{16,10} palette (@Fusion.Shape) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=54) rfl))

theorem l0_55 : Known.{16,10} palette (@Fusion.Shape.atom) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=55) rfl))

theorem l0_56 : Known.{16,10} palette (@Fusion.Shape.pendant) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=56) rfl))

theorem l0_57 : Known.{16,10} palette (@Fusion.Shape.bridge) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=57) rfl))

theorem l0_58 : Known.{16,10} palette (@Fusion.Shape.spray) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=58) rfl))

theorem l0_6 : Known.{16,8} palette (Sort 6) 0 :=
  Known.ofSeed.{16,8} (basic (List.mem_of_getElem? (i:=6) rfl))

theorem l0_7 : Known.{16,9} palette (Sort 7) 0 :=
  Known.ofSeed.{16,9} (basic (List.mem_of_getElem? (i:=7) rfl))

theorem l0_8 : Known.{16,10} palette (Sort 8) 0 :=
  Known.ofSeed.{16,10} (basic (List.mem_of_getElem? (i:=8) rfl))

theorem l0_8_14 : Known.{16,10} palette (@List.map.{0,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{0}) (l:=binaryBasis.{0,8}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l0_9 : Known.{16,11} palette (Sort 9) 0 :=
  Known.ofSeed.{16,11} (basic (List.mem_of_getElem? (i:=9) rfl))

theorem l10_0 : Known.{16,10} palette (@List.{8}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l10_1 : Known.{16,10} palette (@List.nil.{8}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l10_12 : Known.{16,10} palette (@List.filter.{8}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=12) rfl))

theorem l10_13 : Known.{16,10} palette (@List.getD.{8}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=13) rfl))

theorem l10_18 : Known.{16,10} palette (@List.Mem.{8}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=18) rfl))

theorem l10_19 : Known.{16,10} palette (@Eq.{9}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l10_2 : Known.{16,10} palette (@List.cons.{8}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l10_21 : Known.{16,10} palette (@Exists.{9}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=21) rfl))

theorem l10_22 : Known.{16,10} palette (@Classical.choose.{9}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=22) rfl))

theorem l10_24 : Known.{16,10} palette (@dite.{9}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l10_25 : Known.{16,10} palette (@cast.{9}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=25) rfl))

theorem l10_26 : Known.{16,10} palette (@Subtype.{9}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=26) rfl))

theorem l10_27 : Known.{16,10} palette (@Subtype.mk.{9}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=27) rfl))

theorem l10_28 : Known.{16,10} palette (@Subtype.val.{9}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=28) rfl))

theorem l10_3 : Known.{16,10} palette (@List.append.{8}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l10_4 : Known.{16,10} palette (@List.length.{8}) 0 :=
  Known.ofSeed.{16,10} (single (l:=unaryBasis.{8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l11_19 : Known.{16,11} palette (@Eq.{10}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l11_24 : Known.{16,11} palette (@dite.{10}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l11_31 : Known.{16,11} palette (@Fusion.Dot.casesOn.{10}) 0 :=
  Known.ofSeed.{16,11} (single (l:=unaryBasis.{9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=31) rfl))

theorem l1_0_0 : Known.{16,3} palette (@ULift.{1,0}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l1_0_1 : Known.{16,2} palette (@ULift.up.{1,0}) 0 :=
  Known.ofSeed.{16,2} (double (r:=group.{1}) (l:=binaryBasis.{1,0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l1_0_10 : Known.{16,3} palette (@Sigma.{1,0}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l1_0_11 : Known.{16,3} palette (@Sigma.mk.{1,0}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l1_0_12 : Known.{16,3} palette (@Sigma.fst.{1,0}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=12) rfl))

theorem l1_0_13 : Known.{16,3} palette (@Sigma.snd.{1,0}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=13) rfl))

theorem l1_1_0 : Known.{16,3} palette (@ULift.{1,1}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,1}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l1_1_1 : Known.{16,3} palette (@ULift.up.{1,1}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,1}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l1_1_3 : Known.{16,3} palette (@Prod.{1,1}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,1}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l1_1_4 : Known.{16,3} palette (@Prod.mk.{1,1}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,1}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l1_1_7 : Known.{16,3} palette (@Sum.{1,1}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{1}) (l:=binaryBasis.{1,1}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l2_0 : Known.{16,2} palette (@List.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l2_0_0 : Known.{16,4} palette (@ULift.{2,0}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,0}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l2_0_1 : Known.{16,3} palette (@ULift.up.{2,0}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{2}) (l:=binaryBasis.{2,0}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l2_1 : Known.{16,2} palette (@List.nil.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l2_14 : Known.{16,2} palette (@Option.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l2_15 : Known.{16,2} palette (@Option.none.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l2_16 : Known.{16,2} palette (@Option.some.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l2_1_0 : Known.{16,4} palette (@ULift.{2,1}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l2_1_1 : Known.{16,3} palette (@ULift.up.{2,1}) 0 :=
  Known.ofSeed.{16,3} (double (r:=group.{2}) (l:=binaryBasis.{2,1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l2_1_10 : Known.{16,4} palette (@Sigma.{2,1}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l2_1_11 : Known.{16,4} palette (@Sigma.mk.{2,1}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l2_1_12 : Known.{16,4} palette (@Sigma.fst.{2,1}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=12) rfl))

theorem l2_1_13 : Known.{16,4} palette (@Sigma.snd.{2,1}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=13) rfl))

theorem l2_2 : Known.{16,2} palette (@List.cons.{0}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l2_25 : Known.{16,2} palette (@cast.{1}) 0 :=
  Known.ofSeed.{16,2} (single (l:=unaryBasis.{0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=25) rfl))

theorem l2_2_0 : Known.{16,4} palette (@ULift.{2,2}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,2}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l2_2_1 : Known.{16,4} palette (@ULift.up.{2,2}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,2}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l2_2_3 : Known.{16,4} palette (@Prod.{2,2}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,2}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l2_2_4 : Known.{16,4} palette (@Prod.mk.{2,2}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,2}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l2_2_7 : Known.{16,4} palette (@Sum.{2,2}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{2}) (l:=binaryBasis.{2,2}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l3_0 : Known.{16,3} palette (@List.{1}) 0 :=
  Known.ofSeed.{16,3} (single (l:=unaryBasis.{1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l3_0_0 : Known.{16,5} palette (@ULift.{3,0}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,0}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l3_0_1 : Known.{16,4} palette (@ULift.up.{3,0}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{3}) (l:=binaryBasis.{3,0}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l3_1 : Known.{16,3} palette (@List.nil.{1}) 0 :=
  Known.ofSeed.{16,3} (single (l:=unaryBasis.{1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l3_14 : Known.{16,3} palette (@Option.{1}) 0 :=
  Known.ofSeed.{16,3} (single (l:=unaryBasis.{1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l3_15 : Known.{16,3} palette (@Option.none.{1}) 0 :=
  Known.ofSeed.{16,3} (single (l:=unaryBasis.{1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l3_16 : Known.{16,3} palette (@Option.some.{1}) 0 :=
  Known.ofSeed.{16,3} (single (l:=unaryBasis.{1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l3_19 : Known.{16,3} palette (@Eq.{2}) 0 :=
  Known.ofSeed.{16,3} (single (l:=unaryBasis.{1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l3_1_0 : Known.{16,5} palette (@ULift.{3,1}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,1}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l3_1_1 : Known.{16,4} palette (@ULift.up.{3,1}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{3}) (l:=binaryBasis.{3,1}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l3_2 : Known.{16,3} palette (@List.cons.{1}) 0 :=
  Known.ofSeed.{16,3} (single (l:=unaryBasis.{1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l3_24 : Known.{16,3} palette (@dite.{2}) 0 :=
  Known.ofSeed.{16,3} (single (l:=unaryBasis.{1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l3_25 : Known.{16,3} palette (@cast.{2}) 0 :=
  Known.ofSeed.{16,3} (single (l:=unaryBasis.{1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=25) rfl))

theorem l3_2_0 : Known.{16,5} palette (@ULift.{3,2}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l3_2_1 : Known.{16,4} palette (@ULift.up.{3,2}) 0 :=
  Known.ofSeed.{16,4} (double (r:=group.{3}) (l:=binaryBasis.{3,2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l3_2_10 : Known.{16,5} palette (@Sigma.{3,2}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l3_2_11 : Known.{16,5} palette (@Sigma.mk.{3,2}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l3_2_12 : Known.{16,5} palette (@Sigma.fst.{3,2}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=12) rfl))

theorem l3_2_13 : Known.{16,5} palette (@Sigma.snd.{3,2}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=13) rfl))

theorem l3_3_0 : Known.{16,5} palette (@ULift.{3,3}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,3}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l3_3_1 : Known.{16,5} palette (@ULift.up.{3,3}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,3}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l3_3_3 : Known.{16,5} palette (@Prod.{3,3}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,3}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l3_3_4 : Known.{16,5} palette (@Prod.mk.{3,3}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,3}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l3_3_7 : Known.{16,5} palette (@Sum.{3,3}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{3}) (l:=binaryBasis.{3,3}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l4_0 : Known.{16,4} palette (@List.{2}) 0 :=
  Known.ofSeed.{16,4} (single (l:=unaryBasis.{2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l4_0_0 : Known.{16,6} palette (@ULift.{4,0}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,0}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l4_0_1 : Known.{16,5} palette (@ULift.up.{4,0}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{4}) (l:=binaryBasis.{4,0}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l4_1 : Known.{16,4} palette (@List.nil.{2}) 0 :=
  Known.ofSeed.{16,4} (single (l:=unaryBasis.{2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l4_14 : Known.{16,4} palette (@Option.{2}) 0 :=
  Known.ofSeed.{16,4} (single (l:=unaryBasis.{2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l4_15 : Known.{16,4} palette (@Option.none.{2}) 0 :=
  Known.ofSeed.{16,4} (single (l:=unaryBasis.{2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l4_16 : Known.{16,4} palette (@Option.some.{2}) 0 :=
  Known.ofSeed.{16,4} (single (l:=unaryBasis.{2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l4_19 : Known.{16,4} palette (@Eq.{3}) 0 :=
  Known.ofSeed.{16,4} (single (l:=unaryBasis.{2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l4_1_0 : Known.{16,6} palette (@ULift.{4,1}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,1}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l4_1_1 : Known.{16,5} palette (@ULift.up.{4,1}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{4}) (l:=binaryBasis.{4,1}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l4_2 : Known.{16,4} palette (@List.cons.{2}) 0 :=
  Known.ofSeed.{16,4} (single (l:=unaryBasis.{2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l4_24 : Known.{16,4} palette (@dite.{3}) 0 :=
  Known.ofSeed.{16,4} (single (l:=unaryBasis.{2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l4_25 : Known.{16,4} palette (@cast.{3}) 0 :=
  Known.ofSeed.{16,4} (single (l:=unaryBasis.{2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=25) rfl))

theorem l4_2_0 : Known.{16,6} palette (@ULift.{4,2}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,2}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l4_2_1 : Known.{16,5} palette (@ULift.up.{4,2}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{4}) (l:=binaryBasis.{4,2}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l4_3_0 : Known.{16,6} palette (@ULift.{4,3}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l4_3_1 : Known.{16,5} palette (@ULift.up.{4,3}) 0 :=
  Known.ofSeed.{16,5} (double (r:=group.{4}) (l:=binaryBasis.{4,3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l4_3_10 : Known.{16,6} palette (@Sigma.{4,3}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l4_3_11 : Known.{16,6} palette (@Sigma.mk.{4,3}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l4_3_12 : Known.{16,6} palette (@Sigma.fst.{4,3}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=12) rfl))

theorem l4_3_13 : Known.{16,6} palette (@Sigma.snd.{4,3}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=13) rfl))

theorem l4_4_0 : Known.{16,6} palette (@ULift.{4,4}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,4}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l4_4_1 : Known.{16,6} palette (@ULift.up.{4,4}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,4}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l4_4_3 : Known.{16,6} palette (@Prod.{4,4}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,4}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l4_4_4 : Known.{16,6} palette (@Prod.mk.{4,4}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,4}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l4_4_7 : Known.{16,6} palette (@Sum.{4,4}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{4}) (l:=binaryBasis.{4,4}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l5_0 : Known.{16,5} palette (@List.{3}) 0 :=
  Known.ofSeed.{16,5} (single (l:=unaryBasis.{3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l5_0_0 : Known.{16,7} palette (@ULift.{5,0}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,0}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l5_0_1 : Known.{16,6} palette (@ULift.up.{5,0}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{5}) (l:=binaryBasis.{5,0}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l5_1 : Known.{16,5} palette (@List.nil.{3}) 0 :=
  Known.ofSeed.{16,5} (single (l:=unaryBasis.{3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l5_14 : Known.{16,5} palette (@Option.{3}) 0 :=
  Known.ofSeed.{16,5} (single (l:=unaryBasis.{3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l5_15 : Known.{16,5} palette (@Option.none.{3}) 0 :=
  Known.ofSeed.{16,5} (single (l:=unaryBasis.{3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l5_16 : Known.{16,5} palette (@Option.some.{3}) 0 :=
  Known.ofSeed.{16,5} (single (l:=unaryBasis.{3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l5_19 : Known.{16,5} palette (@Eq.{4}) 0 :=
  Known.ofSeed.{16,5} (single (l:=unaryBasis.{3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l5_1_0 : Known.{16,7} palette (@ULift.{5,1}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,1}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l5_1_1 : Known.{16,6} palette (@ULift.up.{5,1}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{5}) (l:=binaryBasis.{5,1}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l5_2 : Known.{16,5} palette (@List.cons.{3}) 0 :=
  Known.ofSeed.{16,5} (single (l:=unaryBasis.{3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l5_24 : Known.{16,5} palette (@dite.{4}) 0 :=
  Known.ofSeed.{16,5} (single (l:=unaryBasis.{3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l5_25 : Known.{16,5} palette (@cast.{4}) 0 :=
  Known.ofSeed.{16,5} (single (l:=unaryBasis.{3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=25) rfl))

theorem l5_2_0 : Known.{16,7} palette (@ULift.{5,2}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,2}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l5_2_1 : Known.{16,6} palette (@ULift.up.{5,2}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{5}) (l:=binaryBasis.{5,2}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l5_3_0 : Known.{16,7} palette (@ULift.{5,3}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,3}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l5_3_1 : Known.{16,6} palette (@ULift.up.{5,3}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{5}) (l:=binaryBasis.{5,3}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l5_4_0 : Known.{16,7} palette (@ULift.{5,4}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l5_4_1 : Known.{16,6} palette (@ULift.up.{5,4}) 0 :=
  Known.ofSeed.{16,6} (double (r:=group.{5}) (l:=binaryBasis.{5,4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l5_4_10 : Known.{16,7} palette (@Sigma.{5,4}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l5_4_11 : Known.{16,7} palette (@Sigma.mk.{5,4}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l5_4_12 : Known.{16,7} palette (@Sigma.fst.{5,4}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=12) rfl))

theorem l5_4_13 : Known.{16,7} palette (@Sigma.snd.{5,4}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=13) rfl))

theorem l5_5_0 : Known.{16,7} palette (@ULift.{5,5}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,5}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l5_5_1 : Known.{16,7} palette (@ULift.up.{5,5}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,5}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l5_5_3 : Known.{16,7} palette (@Prod.{5,5}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,5}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l5_5_4 : Known.{16,7} palette (@Prod.mk.{5,5}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,5}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l5_5_7 : Known.{16,7} palette (@Sum.{5,5}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{5}) (l:=binaryBasis.{5,5}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l6_0 : Known.{16,6} palette (@List.{4}) 0 :=
  Known.ofSeed.{16,6} (single (l:=unaryBasis.{4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l6_0_0 : Known.{16,8} palette (@ULift.{6,0}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,0}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l6_0_1 : Known.{16,7} palette (@ULift.up.{6,0}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{6}) (l:=binaryBasis.{6,0}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l6_1 : Known.{16,6} palette (@List.nil.{4}) 0 :=
  Known.ofSeed.{16,6} (single (l:=unaryBasis.{4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l6_14 : Known.{16,6} palette (@Option.{4}) 0 :=
  Known.ofSeed.{16,6} (single (l:=unaryBasis.{4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l6_15 : Known.{16,6} palette (@Option.none.{4}) 0 :=
  Known.ofSeed.{16,6} (single (l:=unaryBasis.{4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l6_16 : Known.{16,6} palette (@Option.some.{4}) 0 :=
  Known.ofSeed.{16,6} (single (l:=unaryBasis.{4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l6_19 : Known.{16,6} palette (@Eq.{5}) 0 :=
  Known.ofSeed.{16,6} (single (l:=unaryBasis.{4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l6_1_0 : Known.{16,8} palette (@ULift.{6,1}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,1}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l6_1_1 : Known.{16,7} palette (@ULift.up.{6,1}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{6}) (l:=binaryBasis.{6,1}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l6_2 : Known.{16,6} palette (@List.cons.{4}) 0 :=
  Known.ofSeed.{16,6} (single (l:=unaryBasis.{4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l6_24 : Known.{16,6} palette (@dite.{5}) 0 :=
  Known.ofSeed.{16,6} (single (l:=unaryBasis.{4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l6_25 : Known.{16,6} palette (@cast.{5}) 0 :=
  Known.ofSeed.{16,6} (single (l:=unaryBasis.{4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=25) rfl))

theorem l6_2_0 : Known.{16,8} palette (@ULift.{6,2}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,2}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l6_2_1 : Known.{16,7} palette (@ULift.up.{6,2}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{6}) (l:=binaryBasis.{6,2}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l6_3_0 : Known.{16,8} palette (@ULift.{6,3}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,3}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l6_3_1 : Known.{16,7} palette (@ULift.up.{6,3}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{6}) (l:=binaryBasis.{6,3}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l6_4_0 : Known.{16,8} palette (@ULift.{6,4}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,4}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l6_4_1 : Known.{16,7} palette (@ULift.up.{6,4}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{6}) (l:=binaryBasis.{6,4}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l6_5_0 : Known.{16,8} palette (@ULift.{6,5}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l6_5_1 : Known.{16,7} palette (@ULift.up.{6,5}) 0 :=
  Known.ofSeed.{16,7} (double (r:=group.{6}) (l:=binaryBasis.{6,5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l6_5_10 : Known.{16,8} palette (@Sigma.{6,5}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l6_5_11 : Known.{16,8} palette (@Sigma.mk.{6,5}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l6_5_12 : Known.{16,8} palette (@Sigma.fst.{6,5}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=12) rfl))

theorem l6_5_13 : Known.{16,8} palette (@Sigma.snd.{6,5}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=13) rfl))

theorem l6_6_0 : Known.{16,8} palette (@ULift.{6,6}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,6}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l6_6_1 : Known.{16,8} palette (@ULift.up.{6,6}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,6}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l6_6_3 : Known.{16,8} palette (@Prod.{6,6}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,6}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l6_6_4 : Known.{16,8} palette (@Prod.mk.{6,6}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,6}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l6_6_7 : Known.{16,8} palette (@Sum.{6,6}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{6}) (l:=binaryBasis.{6,6}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l7_0 : Known.{16,7} palette (@List.{5}) 0 :=
  Known.ofSeed.{16,7} (single (l:=unaryBasis.{5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l7_0_0 : Known.{16,9} palette (@ULift.{7,0}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,0}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l7_0_1 : Known.{16,8} palette (@ULift.up.{7,0}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{7}) (l:=binaryBasis.{7,0}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l7_1 : Known.{16,7} palette (@List.nil.{5}) 0 :=
  Known.ofSeed.{16,7} (single (l:=unaryBasis.{5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l7_14 : Known.{16,7} palette (@Option.{5}) 0 :=
  Known.ofSeed.{16,7} (single (l:=unaryBasis.{5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l7_15 : Known.{16,7} palette (@Option.none.{5}) 0 :=
  Known.ofSeed.{16,7} (single (l:=unaryBasis.{5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l7_16 : Known.{16,7} palette (@Option.some.{5}) 0 :=
  Known.ofSeed.{16,7} (single (l:=unaryBasis.{5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l7_19 : Known.{16,7} palette (@Eq.{6}) 0 :=
  Known.ofSeed.{16,7} (single (l:=unaryBasis.{5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l7_1_0 : Known.{16,9} palette (@ULift.{7,1}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,1}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l7_1_1 : Known.{16,8} palette (@ULift.up.{7,1}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{7}) (l:=binaryBasis.{7,1}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l7_2 : Known.{16,7} palette (@List.cons.{5}) 0 :=
  Known.ofSeed.{16,7} (single (l:=unaryBasis.{5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l7_24 : Known.{16,7} palette (@dite.{6}) 0 :=
  Known.ofSeed.{16,7} (single (l:=unaryBasis.{5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l7_25 : Known.{16,7} palette (@cast.{6}) 0 :=
  Known.ofSeed.{16,7} (single (l:=unaryBasis.{5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=25) rfl))

theorem l7_2_0 : Known.{16,9} palette (@ULift.{7,2}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,2}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l7_2_1 : Known.{16,8} palette (@ULift.up.{7,2}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{7}) (l:=binaryBasis.{7,2}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l7_3_0 : Known.{16,9} palette (@ULift.{7,3}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,3}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l7_3_1 : Known.{16,8} palette (@ULift.up.{7,3}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{7}) (l:=binaryBasis.{7,3}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l7_4_0 : Known.{16,9} palette (@ULift.{7,4}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,4}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l7_4_1 : Known.{16,8} palette (@ULift.up.{7,4}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{7}) (l:=binaryBasis.{7,4}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l7_5_0 : Known.{16,9} palette (@ULift.{7,5}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,5}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l7_5_1 : Known.{16,8} palette (@ULift.up.{7,5}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{7}) (l:=binaryBasis.{7,5}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l7_6_0 : Known.{16,9} palette (@ULift.{7,6}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l7_6_1 : Known.{16,8} palette (@ULift.up.{7,6}) 0 :=
  Known.ofSeed.{16,8} (double (r:=group.{7}) (l:=binaryBasis.{7,6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l7_6_10 : Known.{16,9} palette (@Sigma.{7,6}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l7_6_11 : Known.{16,9} palette (@Sigma.mk.{7,6}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l7_6_12 : Known.{16,9} palette (@Sigma.fst.{7,6}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=12) rfl))

theorem l7_6_13 : Known.{16,9} palette (@Sigma.snd.{7,6}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=13) rfl))

theorem l7_7_0 : Known.{16,9} palette (@ULift.{7,7}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,7}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l7_7_1 : Known.{16,9} palette (@ULift.up.{7,7}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,7}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l7_7_3 : Known.{16,9} palette (@Prod.{7,7}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,7}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l7_7_4 : Known.{16,9} palette (@Prod.mk.{7,7}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,7}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l7_7_7 : Known.{16,9} palette (@Sum.{7,7}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{7}) (l:=binaryBasis.{7,7}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l8_0 : Known.{16,8} palette (@List.{6}) 0 :=
  Known.ofSeed.{16,8} (single (l:=unaryBasis.{6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_0_0 : Known.{16,10} palette (@ULift.{8,0}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,0}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_0_1 : Known.{16,9} palette (@ULift.up.{8,0}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,0}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_0_2 : Known.{16,9} palette (@ULift.down.{8,0}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,0}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_1 : Known.{16,8} palette (@List.nil.{6}) 0 :=
  Known.ofSeed.{16,8} (single (l:=unaryBasis.{6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_14 : Known.{16,8} palette (@Option.{6}) 0 :=
  Known.ofSeed.{16,8} (single (l:=unaryBasis.{6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l8_15 : Known.{16,8} palette (@Option.none.{6}) 0 :=
  Known.ofSeed.{16,8} (single (l:=unaryBasis.{6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l8_16 : Known.{16,8} palette (@Option.some.{6}) 0 :=
  Known.ofSeed.{16,8} (single (l:=unaryBasis.{6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l8_19 : Known.{16,8} palette (@Eq.{7}) 0 :=
  Known.ofSeed.{16,8} (single (l:=unaryBasis.{6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l8_1_0 : Known.{16,10} palette (@ULift.{8,1}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,1}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_1_1 : Known.{16,9} palette (@ULift.up.{8,1}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,1}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_1_2 : Known.{16,9} palette (@ULift.down.{8,1}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,1}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_2 : Known.{16,8} palette (@List.cons.{6}) 0 :=
  Known.ofSeed.{16,8} (single (l:=unaryBasis.{6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_24 : Known.{16,8} palette (@dite.{7}) 0 :=
  Known.ofSeed.{16,8} (single (l:=unaryBasis.{6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l8_25 : Known.{16,8} palette (@cast.{7}) 0 :=
  Known.ofSeed.{16,8} (single (l:=unaryBasis.{6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=25) rfl))

theorem l8_2_0 : Known.{16,10} palette (@ULift.{8,2}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,2}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_2_1 : Known.{16,9} palette (@ULift.up.{8,2}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,2}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_2_2 : Known.{16,9} palette (@ULift.down.{8,2}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,2}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_3_0 : Known.{16,10} palette (@ULift.{8,3}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,3}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_3_1 : Known.{16,9} palette (@ULift.up.{8,3}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,3}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_3_2 : Known.{16,9} palette (@ULift.down.{8,3}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,3}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_4_0 : Known.{16,10} palette (@ULift.{8,4}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,4}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_4_1 : Known.{16,9} palette (@ULift.up.{8,4}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,4}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_4_2 : Known.{16,9} palette (@ULift.down.{8,4}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,4}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_5_0 : Known.{16,10} palette (@ULift.{8,5}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,5}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_5_1 : Known.{16,9} palette (@ULift.up.{8,5}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,5}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_5_2 : Known.{16,9} palette (@ULift.down.{8,5}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,5}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_6_0 : Known.{16,10} palette (@ULift.{8,6}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,6}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_6_1 : Known.{16,9} palette (@ULift.up.{8,6}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,6}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_6_2 : Known.{16,9} palette (@ULift.down.{8,6}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,6}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_7_0 : Known.{16,10} palette (@ULift.{8,7}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_7_1 : Known.{16,9} palette (@ULift.up.{8,7}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_7_10 : Known.{16,10} palette (@Sigma.{8,7}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=10) rfl))

theorem l8_7_11 : Known.{16,10} palette (@Sigma.mk.{8,7}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=11) rfl))

theorem l8_7_12 : Known.{16,10} palette (@Sigma.fst.{8,7}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=12) rfl))

theorem l8_7_13 : Known.{16,10} palette (@Sigma.snd.{8,7}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=13) rfl))

theorem l8_7_2 : Known.{16,9} palette (@ULift.down.{8,7}) 0 :=
  Known.ofSeed.{16,9} (double (r:=group.{8}) (l:=binaryBasis.{8,7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_8_0 : Known.{16,10} palette (@ULift.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l8_8_1 : Known.{16,10} palette (@ULift.up.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l8_8_14 : Known.{16,10} palette (@List.map.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l8_8_15 : Known.{16,10} palette (@List.flatMap.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l8_8_2 : Known.{16,10} palette (@ULift.down.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l8_8_3 : Known.{16,10} palette (@Prod.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=3) rfl))

theorem l8_8_4 : Known.{16,10} palette (@Prod.mk.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=4) rfl))

theorem l8_8_5 : Known.{16,10} palette (@Prod.fst.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=5) rfl))

theorem l8_8_6 : Known.{16,10} palette (@Prod.snd.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=6) rfl))

theorem l8_8_7 : Known.{16,10} palette (@Sum.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl))

theorem l8_8_8 : Known.{16,10} palette (@Sum.inl.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl))

theorem l8_8_9 : Known.{16,10} palette (@Sum.inr.{8,8}) 0 :=
  Known.ofSeed.{16,10} (double (r:=group.{8}) (l:=binaryBasis.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=9) rfl))

theorem l9_0 : Known.{16,9} palette (@List.{7}) 0 :=
  Known.ofSeed.{16,9} (single (l:=unaryBasis.{7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl))

theorem l9_1 : Known.{16,9} palette (@List.nil.{7}) 0 :=
  Known.ofSeed.{16,9} (single (l:=unaryBasis.{7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=1) rfl))

theorem l9_14 : Known.{16,9} palette (@Option.{7}) 0 :=
  Known.ofSeed.{16,9} (single (l:=unaryBasis.{7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=14) rfl))

theorem l9_15 : Known.{16,9} palette (@Option.none.{7}) 0 :=
  Known.ofSeed.{16,9} (single (l:=unaryBasis.{7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=15) rfl))

theorem l9_16 : Known.{16,9} palette (@Option.some.{7}) 0 :=
  Known.ofSeed.{16,9} (single (l:=unaryBasis.{7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=16) rfl))

theorem l9_19 : Known.{16,9} palette (@Eq.{8}) 0 :=
  Known.ofSeed.{16,9} (single (l:=unaryBasis.{7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=19) rfl))

theorem l9_2 : Known.{16,9} palette (@List.cons.{7}) 0 :=
  Known.ofSeed.{16,9} (single (l:=unaryBasis.{7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl))

theorem l9_24 : Known.{16,9} palette (@dite.{8}) 0 :=
  Known.ofSeed.{16,9} (single (l:=unaryBasis.{7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=24) rfl))

theorem l9_25 : Known.{16,9} palette (@cast.{8}) 0 :=
  Known.ofSeed.{16,9} (single (l:=unaryBasis.{7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=25) rfl))

end Chart

end
end ReturnLaw.Clock
