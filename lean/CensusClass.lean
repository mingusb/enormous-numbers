import CensusParameters

namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_narrow {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (arrows points (constant Prop)) (constant Prop))) e (fun M _ => @Etching.narrow M) 100 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.truth
    let h2 := e.with (arrows points (constant Prop))
    let h3 := h2.with (constant (Type 1))
    let h4 := Domain.member.arrow Domain.obj
    let h5 := h3.with (arrows (constant Member) points)
    let h6 := h5.with points
    let h11 := Domain.obj.last h5
    let h13 := h6.with (constant Member)
    let h14 := Domain.member.last h6
    let h26 := ((((h4.last h3).under Domain.obj).under Domain.member).ap h14).test (h11.under Domain.member)
    let h27 := ((h14.fiber).test ((((Domain.index.last h2).under h4).under Domain.obj).under Domain.member)).and h26
    let h29 := (((((h1.last e).under Domain.index).under h4).under Domain.obj).ap h11).iff (Domain.member.some h27)
    exact (h1.abstract Domain.truth (Domain.index.some (h4.some (Domain.obj.every h29))))
  decide

theorem Visible.l_grades {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (arrows (constant Nat) points) (arrows (arrows (constant Type) points) (arrows (arrows (constant Element) points) (arrows (arrows points (arrows points points)) (arrows (arrows (arrows points (constant Prop)) points) (constant Prop))))))) e (fun M _ => @Etching.grades M) 200 := by
  apply Visible.grow
  · let h1 := Domain.num.arrow Domain.obj
    let h2 := e.with (arrows (constant Nat) points)
    let h3 := Domain.fam.arrow Domain.obj
    let h4 := h2.with (arrows (constant Type) points)
    let h5 := Domain.element.arrow Domain.obj
    let h6 := h4.with (arrows (constant Element) points)
    let h8 := Domain.obj.arrow (Domain.obj.arrow Domain.obj)
    let h9 := h6.with (arrows points (arrows points points))
    let h10 := Domain.obj.arrow Domain.truth
    let h11 := h10.arrow Domain.obj
    let h12 := h9.with (arrows (arrows points (constant Prop)) points)
    let h13 := Domain.obj.arrow Domain.num
    let h14 := h12.with (arrows points (constant Nat))
    let h16 := h13.last h12
    let h25 := Domain.num.last h14
    let h26 := (((((((h1.last e).under h3).under h5).under h8).under h11).under h13).under Domain.num).ap h25
    let h30 := Domain.num.every (((h16.under Domain.num).ap h26).test (Visible.nat 0 (h14.with (constant Nat))))
    let h40 := ((((((h3.last h2).under h5).under h8).under h11).under h13).under Domain.fam).ap (Domain.fam.last h14)
    let h44 := Domain.fam.every (((h16.under Domain.fam).ap h40).test (Visible.nat 1 (h14.with (constant Type))))
    let h53 := (((((h5.last h4).under h8).under h11).under h13).under Domain.element).ap (Domain.element.last h14)
    let h56 := ((h16.under Domain.element).ap h53).test (Visible.nat 2 (h14.with (constant Element)))
    let h58 := h14.with points
    let h68 := (Domain.obj.last h14).under Domain.obj
    let h70 := Domain.obj.last h58
    let h71 := ((((((h8.last h6).under h11).under h13).under Domain.obj).under Domain.obj).ap h68).ap h70
    let h74 := (((h16.under Domain.obj).under Domain.obj).ap h71).test (Visible.nat 3 (h58.with points))
    let h77 := h14.with (arrows points (constant Prop))
    let h79 := h10.last h14
    let h88 := ((h16.under h10).ap ((((h11.last h9).under h13).under h10).ap h79)).test (Visible.nat 4 h77)
    let h91 := (Domain.obj.every (Domain.obj.every h74)).and (h10.every (((Visible.l_narrow h77).ap h79).imp h88))
    let h96 := h11.abstract Domain.truth (h13.some (h30.and (h44.and ((Domain.element.every h56).and h91))))
    let h97 := h11.arrow Domain.truth
    let h99 := h8.arrow h97
    let h101 := h5.arrow h99
    exact (h1.abstract (h3.arrow h101) (h3.abstract h101 (h5.abstract h99 (h8.abstract h97 h96))))
  decide

theorem Visible.l_separated {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (arrows (constant Nat) points) (arrows (arrows (constant Type) points) (arrows (arrows (constant Element) points) (arrows (arrows points (arrows points points)) (arrows (arrows (arrows points (constant Prop)) points) (constant Prop))))))) e (fun M _ => @Etching.separated M) 300 := by
  apply Visible.grow
  · let h1 := Domain.num.arrow Domain.obj
    let h2 := e.with (arrows (constant Nat) points)
    let h3 := Domain.fam.arrow Domain.obj
    let h4 := h2.with (arrows (constant Type) points)
    let h5 := Domain.element.arrow Domain.obj
    let h6 := h4.with (arrows (constant Element) points)
    let h8 := Domain.obj.arrow (Domain.obj.arrow Domain.obj)
    let h9 := h6.with (arrows points (arrows points points))
    let h10 := Domain.obj.arrow Domain.truth
    let h11 := h10.arrow Domain.obj
    let h12 := h9.with (arrows (arrows points (constant Prop)) points)
    let h13 := h12.with (constant Nat)
    let h14 := h13.with (constant Nat)
    let h19 := ((((h1.last e).under h3).under h5).under h8).under h11
    let h21 := (h19.under Domain.num).under Domain.num
    let h23 := (Domain.num.last h12).under Domain.num
    let h25 := Domain.num.last h13
    let h32 := h12.with (constant Type)
    let h33 := h32.with (constant Type)
    let h39 := (((((h3.last h2).under h5).under h8).under h11).under Domain.fam).under Domain.fam
    let h41 := (Domain.fam.last h12).under Domain.fam
    let h43 := Domain.fam.last h32
    let h50 := h12.with (constant Element)
    let h51 := h50.with (constant Element)
    let h56 := ((((h5.last h4).under h8).under h11).under Domain.element).under Domain.element
    let h58 := (Domain.element.last h12).under Domain.element
    let h60 := Domain.element.last h50
    let h66 := Domain.element.every (Domain.element.every (((h56.ap h58).test (h56.ap h60)).imp (h58.test h60)))
    let h67 := h12.with points
    let h68 := h67.with points
    let h69 := h68.with points
    let h70 := h69.with points
    let h76 := (((((h8.last h6).under h11).under Domain.obj).under Domain.obj).under Domain.obj).under Domain.obj
    let h80 := (((Domain.obj.last h12).under Domain.obj).under Domain.obj).under Domain.obj
    let h84 := ((Domain.obj.last h67).under Domain.obj).under Domain.obj
    let h87 := (Domain.obj.last h68).under Domain.obj
    let h89 := Domain.obj.last h69
    let h95 := (((h76.ap h80).ap h84).test ((h76.ap h87).ap h89)).imp ((h80.test h87).and (h84.test h89))
    let h100 := h12.with (arrows points (constant Prop))
    let h102 := Visible.l_narrow (h100.with (arrows points (constant Prop)))
    let h103 := h10.last h12
    let h104 := h103.under h10
    let h106 := h10.last h100
    let h109 := (h11.last h9).under h10
    let h110 := h109.under h10
    let h117 := (h102.ap h104).imp ((h102.ap h106).imp (((h110.ap h104).test (h110.ap h106)).imp (h104.test h106)))
    let h127 := (h109.ap h103).test ((h19.under h10).ap (Visible.nat 0 h100))
    let h130 := (h10.every (h10.every h117)).and (h10.every ((((Visible.l_narrow h100).ap h103).neg).imp h127))
    let h132 := h66.and ((Domain.obj.every (Domain.obj.every (Domain.obj.every (Domain.obj.every h95)))).and h130)
    let h133 := (Domain.fam.every (Domain.fam.every (((h39.ap h41).test (h39.ap h43)).imp (h41.test h43)))).and h132
    let h134 := (Domain.num.every (Domain.num.every (((h21.ap h23).test (h21.ap h25)).imp (h23.test h25)))).and h133
    let h136 := h11.arrow Domain.truth
    let h138 := h8.arrow h136
    let h140 := h5.arrow h138
    let h141 := h3.abstract h140 (h5.abstract h138 (h8.abstract h136 (h11.abstract Domain.truth h134)))
    exact (h1.abstract (h3.arrow h140) h141)
  decide

theorem Visible.l_generated {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (arrows (constant Nat) points) (arrows (arrows (constant Type) points) (arrows (arrows (constant Element) points) (arrows (arrows points (arrows points points)) (arrows (arrows (arrows points (constant Prop)) points) (constant Prop))))))) e (fun M _ => @Etching.generated M) 400 := by
  apply Visible.grow
  · let h1 := Domain.num.arrow Domain.obj
    let h2 := e.with (arrows (constant Nat) points)
    let h3 := Domain.fam.arrow Domain.obj
    let h4 := h2.with (arrows (constant Type) points)
    let h5 := Domain.element.arrow Domain.obj
    let h6 := h4.with (arrows (constant Element) points)
    let h8 := Domain.obj.arrow (Domain.obj.arrow Domain.obj)
    let h9 := h6.with (arrows points (arrows points points))
    let h10 := Domain.obj.arrow Domain.truth
    let h11 := h10.arrow Domain.obj
    let h12 := h9.with (arrows (arrows points (constant Prop)) points)
    let h13 := h12.with (arrows points (constant Prop))
    let h14 := h13.with (constant Nat)
    let h15 := h10.last h12
    let h24 := Domain.num.last h13
    let h25 := (((((((h1.last e).under h3).under h5).under h8).under h11).under h10).under Domain.num).ap h24
    let h28 := h13.with (constant Type)
    let h37 := ((((((h3.last h2).under h5).under h8).under h11).under h10).under Domain.fam).ap (Domain.fam.last h13)
    let h40 := h13.with (constant Element)
    let h48 := (((((h5.last h4).under h8).under h11).under h10).under Domain.element).ap (Domain.element.last h13)
    let h51 := h13.with points
    let h52 := h51.with points
    let h53 := h15.under Domain.obj
    let h54 := h53.under Domain.obj
    let h55 := Domain.obj.last h13
    let h56 := h55.under Domain.obj
    let h58 := Domain.obj.last h51
    let h67 := h54.ap (((((((h8.last h6).under h11).under h10).under Domain.obj).under Domain.obj).ap h56).ap h58)
    let h72 := h13.with (arrows points (constant Prop))
    let h74 := h10.last h13
    let h76 := h72.with points
    let h78 := Domain.obj.last h72
    let h80 := h15.under h10
    let h89 := h80.ap ((((h11.last h9).under h10).under h10).ap h74)
    let h90 := (Domain.obj.every (((h74.under Domain.obj).ap h78).imp ((h80.under Domain.obj).ap h78))).imp h89
    let h95 := (h10.every (((Visible.l_narrow h72).ap h74).imp h90)).imp (Domain.obj.every (h53.ap h55))
    let h96 := (Domain.obj.every (Domain.obj.every ((h54.ap h56).imp ((h54.ap h58).imp h67)))).imp h95
    let h97 := (Domain.element.every ((h15.under Domain.element).ap h48)).imp h96
    let h98 := (Domain.fam.every ((h15.under Domain.fam).ap h37)).imp h97
    let h101 := h11.abstract Domain.truth (h10.every ((Domain.num.every ((h15.under Domain.num).ap h25)).imp h98))
    let h102 := h11.arrow Domain.truth
    let h104 := h8.arrow h102
    let h106 := h5.arrow h104
    exact (h1.abstract (h3.arrow h106) (h3.abstract h106 (h5.abstract h104 (h8.abstract h102 h101))))
  decide

end
end Census
