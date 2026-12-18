import DovetailUpper

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem merge {l r : Fusion.Medium} {s t} (a : Knows.{9} l s) (b : Knows.{9} r t) :
    Knows.{9} (l ++ r) (1+s+1+t+1) := by
  have w := atom.{9} (a:=@List.append Fusion.Reaction) (singleOp (fits Fusion.Reaction)
    (List.mem_of_getElem? (i:=2) rfl))
  exact app99 (app99 w a) b

set_option maxRecDepth 8192 in
theorem hasBandList : Knows.{9} Fusion.strata.flatten 3581 :=
  merge hasLocal0 <|
  merge hasNext0 <|
  merge hasMove00 <|
  merge hasMove01 <|
  merge hasMove02 <|
  merge hasMove03 <|
  merge hasMove04 <|
  merge hasMove05 <|
  merge hasMove06 <|
  merge hasMove07 <|
  merge hasLocal1 <|
  merge hasNext1 <|
  merge hasMove11 <|
  merge hasMove12 <|
  merge hasMove13 <|
  merge hasMove14 <|
  merge hasMove15 <|
  merge hasMove16 <|
  merge hasMove17 <|
  merge hasLocal2 <|
  merge hasNext2 <|
  merge hasMove22 <|
  merge hasMove23 <|
  merge hasMove24 <|
  merge hasMove25 <|
  merge hasMove26 <|
  merge hasMove27 <|
  merge hasLocal3 <|
  merge hasNext3 <|
  merge hasMove33 <|
  merge hasMove34 <|
  merge hasMove35 <|
  merge hasMove36 <|
  merge hasMove37 <|
  merge hasLocal4 <|
  merge hasNext4 <|
  merge hasMove44 <|
  merge hasMove45 <|
  merge hasMove46 <|
  merge hasMove47 <|
  merge hasLocal5 <|
  merge hasNext5 <|
  merge hasMove55 <|
  merge hasMove56 <|
  merge hasMove57 <|
  merge hasLocal6 <|
  merge hasNext6 <|
  merge hasMove66 <|
  merge hasMove67 <|
  merge hasLocal7 <|
  merge hasMove77 <|
  hasNilG

theorem hasCycleOnly : Knows.{9} ([Fusion.cycle]) 57 := by
  have u0 := hasConsG.any home
  have u1 := hasCycleR.any home
  have u2 := app99 u0 u1
  have u3 := hasNilG.any home
  have u4 := app99 u2 u3
  exact u4

theorem hasMedium : Knows.{9} Fusion.medium 6161 := by
  unfold Fusion.medium Fusion.recipes
  rw [List.flatten_append]
  exact merge (merge hasBasic <| merge hasStructures <| merge hasShapes <| merge hasCycleOnly <| merge hasChainsKit <| merge hasArithmeticR <| merge hasSamplesR <| hasNilG) hasBandList

end
end Dovetail.Code
