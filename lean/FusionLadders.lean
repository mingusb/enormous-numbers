import FusionDescent

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem native0 : layer.{0} ∈ recipes :=
  List.mem_append_right _ (show layer.{0} ∈ strata from by
    exact List.mem_cons_self)
theorem ground0 : Domain (Type 0) 1 :=
  stocked (useKit native0 (by exact List.mem_cons_self))
theorem samples0 : Domain Sample.{0} 1 :=
  stocked (useKit native0 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem design0 : Source (fun t : Sample.{0} => t.1) 1 :=
  supplied (useKit native0 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem duo0 : Source (@Prod.{0,0}) 1 :=
  supplied (useKit native0 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem mapsTo0 : Source (fun A B : (Type 0) => (A → B)) 1 :=
  supplied (useKit native0 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem array0 : Source (@List.{0}) 1 :=
  supplied (useKit native0 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem combine0 : Source (@combine.{0}) 1 :=
  supplied (useKit native0 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem constant0 : Source (@constant.{0}) 1 :=
  supplied (useKit native0 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem seriesOf0 : Source (@seriesOf.{0}) 1 :=
  supplied (useKit native0 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem pushInto0 : Source (@pushInto.{0}) 1 :=
  supplied (useKit native0 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem applyAt0 : Source (@applyAt.{0}) 1 :=
  supplied (useKit native0 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem rung0 : climb.{0} ∈ recipes :=
  List.mem_append_right _ (show climb.{0} ∈ strata from by
    iterate 1 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem case0 : Source (@caseUp.{0}) 1 :=
  supplied (useKit rung0 (by exact List.mem_cons_self))
theorem label0 : Source (@labelUp.{0}) 1 :=
  supplied (useKit rung0 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem level0 : Source (Type 0) 1 :=
  supplied (useKit rung0 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem sample0 : Source Sample.{0} 1 :=
  supplied (useKit rung0 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link00 : exchange.{0,0} ∈ recipes :=
  List.mem_append_right _ (show exchange.{0,0} ∈ strata from by
    iterate 2 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted00 : Source (@takeUp.{0,0}) 1 :=
  supplied (useKit link00 (by exact List.mem_cons_self))
theorem shift00 : Source (@spaceUp.{0,0}) 1 :=
  supplied (useKit link00 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link01 : exchange.{0,1} ∈ recipes :=
  List.mem_append_right _ (show exchange.{0,1} ∈ strata from by
    iterate 3 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted01 : Source (@takeUp.{0,1}) 1 :=
  supplied (useKit link01 (by exact List.mem_cons_self))
theorem shift01 : Source (@spaceUp.{0,1}) 1 :=
  supplied (useKit link01 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link02 : exchange.{0,2} ∈ recipes :=
  List.mem_append_right _ (show exchange.{0,2} ∈ strata from by
    iterate 4 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted02 : Source (@takeUp.{0,2}) 1 :=
  supplied (useKit link02 (by exact List.mem_cons_self))
theorem shift02 : Source (@spaceUp.{0,2}) 1 :=
  supplied (useKit link02 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link03 : exchange.{0,3} ∈ recipes :=
  List.mem_append_right _ (show exchange.{0,3} ∈ strata from by
    iterate 5 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted03 : Source (@takeUp.{0,3}) 1 :=
  supplied (useKit link03 (by exact List.mem_cons_self))
theorem shift03 : Source (@spaceUp.{0,3}) 1 :=
  supplied (useKit link03 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link04 : exchange.{0,4} ∈ recipes :=
  List.mem_append_right _ (show exchange.{0,4} ∈ strata from by
    iterate 6 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted04 : Source (@takeUp.{0,4}) 1 :=
  supplied (useKit link04 (by exact List.mem_cons_self))

theorem native1 : layer.{1} ∈ recipes :=
  List.mem_append_right _ (show layer.{1} ∈ strata from by
    iterate 10 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem ground1 : Domain (Type 1) 1 :=
  stocked (useKit native1 (by exact List.mem_cons_self))
theorem samples1 : Domain Sample.{1} 1 :=
  stocked (useKit native1 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem design1 : Source (fun t : Sample.{1} => t.1) 1 :=
  supplied (useKit native1 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem duo1 : Source (@Prod.{1,1}) 1 :=
  supplied (useKit native1 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem mapsTo1 : Source (fun A B : (Type 1) => (A → B)) 1 :=
  supplied (useKit native1 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem array1 : Source (@List.{1}) 1 :=
  supplied (useKit native1 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem combine1 : Source (@combine.{1}) 1 :=
  supplied (useKit native1 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem constant1 : Source (@constant.{1}) 1 :=
  supplied (useKit native1 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem seriesOf1 : Source (@seriesOf.{1}) 1 :=
  supplied (useKit native1 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem pushInto1 : Source (@pushInto.{1}) 1 :=
  supplied (useKit native1 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem applyAt1 : Source (@applyAt.{1}) 1 :=
  supplied (useKit native1 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem rung1 : climb.{1} ∈ recipes :=
  List.mem_append_right _ (show climb.{1} ∈ strata from by
    iterate 11 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem case1 : Source (@caseUp.{1}) 1 :=
  supplied (useKit rung1 (by exact List.mem_cons_self))
theorem label1 : Source (@labelUp.{1}) 1 :=
  supplied (useKit rung1 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem level1 : Source (Type 1) 1 :=
  supplied (useKit rung1 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem sample1 : Source Sample.{1} 1 :=
  supplied (useKit rung1 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link11 : exchange.{1,1} ∈ recipes :=
  List.mem_append_right _ (show exchange.{1,1} ∈ strata from by
    iterate 12 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted11 : Source (@takeUp.{1,1}) 1 :=
  supplied (useKit link11 (by exact List.mem_cons_self))
theorem shift11 : Source (@spaceUp.{1,1}) 1 :=
  supplied (useKit link11 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link12 : exchange.{1,2} ∈ recipes :=
  List.mem_append_right _ (show exchange.{1,2} ∈ strata from by
    iterate 13 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted12 : Source (@takeUp.{1,2}) 1 :=
  supplied (useKit link12 (by exact List.mem_cons_self))
theorem shift12 : Source (@spaceUp.{1,2}) 1 :=
  supplied (useKit link12 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link13 : exchange.{1,3} ∈ recipes :=
  List.mem_append_right _ (show exchange.{1,3} ∈ strata from by
    iterate 14 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted13 : Source (@takeUp.{1,3}) 1 :=
  supplied (useKit link13 (by exact List.mem_cons_self))
theorem shift13 : Source (@spaceUp.{1,3}) 1 :=
  supplied (useKit link13 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link14 : exchange.{1,4} ∈ recipes :=
  List.mem_append_right _ (show exchange.{1,4} ∈ strata from by
    iterate 15 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted14 : Source (@takeUp.{1,4}) 1 :=
  supplied (useKit link14 (by exact List.mem_cons_self))

theorem native2 : layer.{2} ∈ recipes :=
  List.mem_append_right _ (show layer.{2} ∈ strata from by
    iterate 19 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem ground2 : Domain (Type 2) 1 :=
  stocked (useKit native2 (by exact List.mem_cons_self))
theorem samples2 : Domain Sample.{2} 1 :=
  stocked (useKit native2 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem design2 : Source (fun t : Sample.{2} => t.1) 1 :=
  supplied (useKit native2 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem duo2 : Source (@Prod.{2,2}) 1 :=
  supplied (useKit native2 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem mapsTo2 : Source (fun A B : (Type 2) => (A → B)) 1 :=
  supplied (useKit native2 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem array2 : Source (@List.{2}) 1 :=
  supplied (useKit native2 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem combine2 : Source (@combine.{2}) 1 :=
  supplied (useKit native2 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem constant2 : Source (@constant.{2}) 1 :=
  supplied (useKit native2 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem seriesOf2 : Source (@seriesOf.{2}) 1 :=
  supplied (useKit native2 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem pushInto2 : Source (@pushInto.{2}) 1 :=
  supplied (useKit native2 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem applyAt2 : Source (@applyAt.{2}) 1 :=
  supplied (useKit native2 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem rung2 : climb.{2} ∈ recipes :=
  List.mem_append_right _ (show climb.{2} ∈ strata from by
    iterate 20 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem case2 : Source (@caseUp.{2}) 1 :=
  supplied (useKit rung2 (by exact List.mem_cons_self))
theorem label2 : Source (@labelUp.{2}) 1 :=
  supplied (useKit rung2 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem level2 : Source (Type 2) 1 :=
  supplied (useKit rung2 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem sample2 : Source Sample.{2} 1 :=
  supplied (useKit rung2 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link22 : exchange.{2,2} ∈ recipes :=
  List.mem_append_right _ (show exchange.{2,2} ∈ strata from by
    iterate 21 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted22 : Source (@takeUp.{2,2}) 1 :=
  supplied (useKit link22 (by exact List.mem_cons_self))
theorem shift22 : Source (@spaceUp.{2,2}) 1 :=
  supplied (useKit link22 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link23 : exchange.{2,3} ∈ recipes :=
  List.mem_append_right _ (show exchange.{2,3} ∈ strata from by
    iterate 22 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted23 : Source (@takeUp.{2,3}) 1 :=
  supplied (useKit link23 (by exact List.mem_cons_self))
theorem shift23 : Source (@spaceUp.{2,3}) 1 :=
  supplied (useKit link23 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link24 : exchange.{2,4} ∈ recipes :=
  List.mem_append_right _ (show exchange.{2,4} ∈ strata from by
    iterate 23 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted24 : Source (@takeUp.{2,4}) 1 :=
  supplied (useKit link24 (by exact List.mem_cons_self))

theorem native3 : layer.{3} ∈ recipes :=
  List.mem_append_right _ (show layer.{3} ∈ strata from by
    iterate 27 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem ground3 : Domain (Type 3) 1 :=
  stocked (useKit native3 (by exact List.mem_cons_self))
theorem samples3 : Domain Sample.{3} 1 :=
  stocked (useKit native3 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem design3 : Source (fun t : Sample.{3} => t.1) 1 :=
  supplied (useKit native3 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem duo3 : Source (@Prod.{3,3}) 1 :=
  supplied (useKit native3 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem mapsTo3 : Source (fun A B : (Type 3) => (A → B)) 1 :=
  supplied (useKit native3 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem array3 : Source (@List.{3}) 1 :=
  supplied (useKit native3 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem combine3 : Source (@combine.{3}) 1 :=
  supplied (useKit native3 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem constant3 : Source (@constant.{3}) 1 :=
  supplied (useKit native3 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem seriesOf3 : Source (@seriesOf.{3}) 1 :=
  supplied (useKit native3 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem pushInto3 : Source (@pushInto.{3}) 1 :=
  supplied (useKit native3 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self))
theorem applyAt3 : Source (@applyAt.{3}) 1 :=
  supplied (useKit native3 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem rung3 : climb.{3} ∈ recipes :=
  List.mem_append_right _ (show climb.{3} ∈ strata from by
    iterate 28 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem case3 : Source (@caseUp.{3}) 1 :=
  supplied (useKit rung3 (by exact List.mem_cons_self))
theorem label3 : Source (@labelUp.{3}) 1 :=
  supplied (useKit rung3 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link33 : exchange.{3,3} ∈ recipes :=
  List.mem_append_right _ (show exchange.{3,3} ∈ strata from by
    iterate 29 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted33 : Source (@takeUp.{3,3}) 1 :=
  supplied (useKit link33 (by exact List.mem_cons_self))
theorem shift33 : Source (@spaceUp.{3,3}) 1 :=
  supplied (useKit link33 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link34 : exchange.{3,4} ∈ recipes :=
  List.mem_append_right _ (show exchange.{3,4} ∈ strata from by
    iterate 30 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem lifted34 : Source (@takeUp.{3,4}) 1 :=
  supplied (useKit link34 (by exact List.mem_cons_self))

theorem native4 : layer.{4} ∈ recipes :=
  List.mem_append_right _ (show layer.{4} ∈ strata from by
    iterate 34 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
theorem ground4 : Domain (Type 4) 1 :=
  stocked (useKit native4 (by exact List.mem_cons_self))
theorem samples4 : Domain Sample.{4} 1 :=
  stocked (useKit native4 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))


end
end Fusion.Bridge
