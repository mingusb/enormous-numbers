import ClockPalette

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

set_option linter.checkUnivs false

def unaryBasis.{i} : List Signal.{max 16 (i+3)} :=
  [constant.{max 16 (i+3),_} (@List.{i}),
   constant.{max 16 (i+3),_} (@List.nil.{i}),
   constant.{max 16 (i+3),_} (@List.cons.{i}),
   constant.{max 16 (i+3),_} (@List.append.{i}),
   constant.{max 16 (i+3),_} (@List.length.{i}),
   constant.{max 16 (i+3),_} (@List.headD.{i}),
   constant.{max 16 (i+3),_} (@List.tail.{i}),
   constant.{max 16 (i+3),_} (@List.flatten.{i}),
   constant.{max 16 (i+3),_} (@List.reverse.{i}),
   constant.{max 16 (i+3),_} (@List.replicate.{i}),
   constant.{max 16 (i+3),_} (@List.drop.{i}),
   constant.{max 16 (i+3),_} (@List.take.{i}),
   constant.{max 16 (i+3),_} (@List.filter.{i}),
   constant.{max 16 (i+3),_} (@List.getD.{i}),
   constant.{max 16 (i+3),_} (@Option.{i}),
   constant.{max 16 (i+3),_} (@Option.none.{i}),
   constant.{max 16 (i+3),_} (@Option.some.{i}),
   constant.{max 16 (i+3),_} (@Option.getD.{i}),
   constant.{max 16 (i+3),_} (@List.Mem.{i}),
   constant.{max 16 (i+3),_} (@Eq.{i+1}),
   constant.{max 16 (i+3),_} (@Eq.refl.{i+1}),
   constant.{max 16 (i+3),_} (@Exists.{i+1}),
   constant.{max 16 (i+3),_} (@Classical.choose.{i+1}),
   constant.{max 16 (i+3),_} (@ite.{i+1}),
   constant.{max 16 (i+3),_} (@dite.{i+1}),
   constant.{max 16 (i+3),_} (@cast.{i+1}),
   constant.{max 16 (i+3),_} (@Subtype.{i+1}),
   constant.{max 16 (i+3),_} (@Subtype.mk.{i+1}),
   constant.{max 16 (i+3),_} (@Subtype.val.{i+1}),
   constant.{max 16 (i+3),_} (@Nat.rec.{i+1}),
   constant.{max 16 (i+3),_} (@Nat.strongRecOn.{i+1}),
   constant.{max 16 (i+3),_} (@Fusion.Dot.casesOn.{i+1}),
   constant.{max 16 (i+3),_} (fun (A : Type i) (l : List A) (j : Nat) (a : A) => (l[j]?).getD a),
   constant.{max 16 (i+3),_} (fun (A : Type i) (a : A) (l : List A) => a ∈ l)]

def logic : List Signal.{16} :=
  [constant.{16,_} (@Eq.{0}),
   constant.{16,_} (@Eq.refl.{0}),
   constant.{16,_} (@Exists.{0}),
   constant.{16,_} (@Classical.choose.{0}),
   constant.{16,_} (@ite.{0}),
   constant.{16,_} (@dite.{0}),
   constant.{16,_} (@cast.{0}),
   constant.{16,_} (@Subtype.{0}),
   constant.{16,_} (@Subtype.mk.{0}),
   constant.{16,_} (@Subtype.val.{0}),
   constant.{16,_} (@Nat.rec.{0}),
   constant.{16,_} (@Nat.strongRecOn.{0}),
   constant.{16,_} (@Fusion.Dot.casesOn.{0})]

def binaryBasis.{i,j} : List Signal.{max 16 (i+2) (j+2)} :=
  [constant.{max 16 (i+2) (j+2),_} (@ULift.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@ULift.up.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@ULift.down.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.mk.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.fst.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.snd.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sum.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sum.inl.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sum.inr.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.mk.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.fst.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.snd.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@List.map.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@List.flatMap.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@List.foldl.{i,j})]

def singles : List (List Signal.{16}) :=
  [logic,unaryBasis.{0},
   unaryBasis.{1},
   unaryBasis.{2},
   unaryBasis.{3},
   unaryBasis.{4},
   unaryBasis.{5},
   unaryBasis.{6},
   unaryBasis.{7},
   unaryBasis.{8},
   unaryBasis.{9},
   unaryBasis.{10},
   unaryBasis.{11},
   unaryBasis.{12},
   unaryBasis.{13}]

def group.{i} : List (List Signal.{max 16 (i+2)}) :=
  [binaryBasis.{i,0},
   binaryBasis.{i,1},
   binaryBasis.{i,2},
   binaryBasis.{i,3},
   binaryBasis.{i,4},
   binaryBasis.{i,5},
   binaryBasis.{i,6},
   binaryBasis.{i,7},
   binaryBasis.{i,8},
   binaryBasis.{i,9},
   binaryBasis.{i,10},
   binaryBasis.{i,11},
   binaryBasis.{i,12},
   binaryBasis.{i,13}]

def doubles : List (List (List Signal.{16})) :=
  [group.{0},group.{1},group.{2},group.{3},group.{4},group.{5},group.{6},group.{7},group.{8},group.{9},group.{10},group.{11},group.{12},group.{13}]

def palette : Kit.{16} :=
  ⟨basics ++ singles.flatten ++ doubles.flatten.flatten, grid.flatten.flatten⟩

end
end ReturnLaw.Clock
