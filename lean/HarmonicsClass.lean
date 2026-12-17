import HarmonicsParameters

namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_narrow {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires varying (fixedAt Prop)) (fixedAt Prop))) e (fun M _ => @Etching.narrow M) 100 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.truth
    let h2 := e.with (Form.obj.map Form.truth)
    let h3 := h2.with Form.classOf
    let h4 := Form.member.map Form.obj
    let h5 := h3.with (Form.member.map Form.obj)
    let h6 := h5.with Form.obj
    let h11 := Form.obj.here h5
    let h13 := h6.with Form.member
    let h14 := Form.member.here h6
    let h26 := ((((h4.here h3).under Form.obj).under Form.member).ap h14).test (h11.under Form.member)
    let h27 := ((h14.fiber).test ((((Form.classOf.here h2).under h4).under Form.obj).under Form.member)).and h26
    let h29 := (((((h1.here e).under Form.classOf).under h4).under Form.obj).ap h11).iff (Form.member.some h27)
    exact (h1.abstract Form.truth (Form.classOf.some (h4.some (Form.obj.every h29))))
  decide

theorem Gate.l_grades {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt Nat) varying) (wires (wires (fixedAt Type) varying) (wires (wires (fixedAt Point.{0}) varying) (wires (wires varying (wires varying varying)) (wires (wires (wires varying (fixedAt Prop)) varying) (fixedAt Prop))))))) e (fun M _ => @Etching.grades M) 200 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.obj
    let h2 := e.with (Form.num.map Form.obj)
    let h3 := Form.fam.map Form.obj
    let h4 := h2.with (Form.fam.map Form.obj)
    let h5 := Form.element.map Form.obj
    let h6 := h4.with (Form.element.map Form.obj)
    let h8 := Form.obj.map (Form.obj.map Form.obj)
    let h9 := h6.with (Form.obj.map (Form.obj.map Form.obj))
    let h10 := Form.obj.map Form.truth
    let h11 := h10.map Form.obj
    let h12 := h9.with ((Form.obj.map Form.truth).map Form.obj)
    let h13 := Form.obj.map Form.num
    let h14 := h12.with (Form.obj.map Form.num)
    let h16 := h13.here h12
    let h25 := Form.num.here h14
    let h26 := (((((((h1.here e).under h3).under h5).under h8).under h11).under h13).under Form.num).ap h25
    let h30 := Form.num.every (((h16.under Form.num).ap h26).test (Gate.nat 0 (h14.with Form.num)))
    let h40 := ((((((h3.here h2).under h5).under h8).under h11).under h13).under Form.fam).ap (Form.fam.here h14)
    let h44 := Form.fam.every (((h16.under Form.fam).ap h40).test (Gate.nat 1 (h14.with Form.fam)))
    let h53 := (((((h5.here h4).under h8).under h11).under h13).under Form.element).ap (Form.element.here h14)
    let h56 := ((h16.under Form.element).ap h53).test (Gate.nat 2 (h14.with Form.element))
    let h58 := h14.with Form.obj
    let h68 := (Form.obj.here h14).under Form.obj
    let h70 := Form.obj.here h58
    let h71 := ((((((h8.here h6).under h11).under h13).under Form.obj).under Form.obj).ap h68).ap h70
    let h74 := (((h16.under Form.obj).under Form.obj).ap h71).test (Gate.nat 3 (h58.with Form.obj))
    let h77 := h14.with (Form.obj.map Form.truth)
    let h79 := h10.here h14
    let h88 := ((h16.under h10).ap ((((h11.here h9).under h13).under h10).ap h79)).test (Gate.nat 4 h77)
    let h91 := (Form.obj.every (Form.obj.every h74)).and (h10.every (((Gate.l_narrow h77).ap h79).imp h88))
    let h96 := h11.abstract Form.truth (h13.some (h30.and (h44.and ((Form.element.every h56).and h91))))
    let h97 := h11.map Form.truth
    let h99 := h8.map h97
    let h101 := h5.map h99
    exact (h1.abstract (h3.map h101) (h3.abstract h101 (h5.abstract h99 (h8.abstract h97 h96))))
  decide

theorem Gate.l_separated {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt Nat) varying) (wires (wires (fixedAt Type) varying) (wires (wires (fixedAt Point.{0}) varying) (wires (wires varying (wires varying varying)) (wires (wires (wires varying (fixedAt Prop)) varying) (fixedAt Prop))))))) e (fun M _ => @Etching.separated M) 300 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.obj
    let h2 := e.with (Form.num.map Form.obj)
    let h3 := Form.fam.map Form.obj
    let h4 := h2.with (Form.fam.map Form.obj)
    let h5 := Form.element.map Form.obj
    let h6 := h4.with (Form.element.map Form.obj)
    let h8 := Form.obj.map (Form.obj.map Form.obj)
    let h9 := h6.with (Form.obj.map (Form.obj.map Form.obj))
    let h10 := Form.obj.map Form.truth
    let h11 := h10.map Form.obj
    let h12 := h9.with ((Form.obj.map Form.truth).map Form.obj)
    let h13 := h12.with Form.num
    let h14 := h13.with Form.num
    let h19 := ((((h1.here e).under h3).under h5).under h8).under h11
    let h21 := (h19.under Form.num).under Form.num
    let h23 := (Form.num.here h12).under Form.num
    let h25 := Form.num.here h13
    let h32 := h12.with Form.fam
    let h33 := h32.with Form.fam
    let h39 := (((((h3.here h2).under h5).under h8).under h11).under Form.fam).under Form.fam
    let h41 := (Form.fam.here h12).under Form.fam
    let h43 := Form.fam.here h32
    let h50 := h12.with Form.element
    let h51 := h50.with Form.element
    let h56 := ((((h5.here h4).under h8).under h11).under Form.element).under Form.element
    let h58 := (Form.element.here h12).under Form.element
    let h60 := Form.element.here h50
    let h66 := Form.element.every (Form.element.every (((h56.ap h58).test (h56.ap h60)).imp (h58.test h60)))
    let h67 := h12.with Form.obj
    let h68 := h67.with Form.obj
    let h69 := h68.with Form.obj
    let h70 := h69.with Form.obj
    let h76 := (((((h8.here h6).under h11).under Form.obj).under Form.obj).under Form.obj).under Form.obj
    let h80 := (((Form.obj.here h12).under Form.obj).under Form.obj).under Form.obj
    let h84 := ((Form.obj.here h67).under Form.obj).under Form.obj
    let h87 := (Form.obj.here h68).under Form.obj
    let h89 := Form.obj.here h69
    let h95 := (((h76.ap h80).ap h84).test ((h76.ap h87).ap h89)).imp ((h80.test h87).and (h84.test h89))
    let h100 := h12.with (Form.obj.map Form.truth)
    let h102 := Gate.l_narrow (h100.with (Form.obj.map Form.truth))
    let h103 := h10.here h12
    let h104 := h103.under h10
    let h106 := h10.here h100
    let h109 := (h11.here h9).under h10
    let h110 := h109.under h10
    let h117 := (h102.ap h104).imp ((h102.ap h106).imp (((h110.ap h104).test (h110.ap h106)).imp (h104.test h106)))
    let h127 := (h109.ap h103).test ((h19.under h10).ap (Gate.nat 0 h100))
    let h130 := (h10.every (h10.every h117)).and (h10.every ((((Gate.l_narrow h100).ap h103).neg).imp h127))
    let h132 := h66.and ((Form.obj.every (Form.obj.every (Form.obj.every (Form.obj.every h95)))).and h130)
    let h133 := (Form.fam.every (Form.fam.every (((h39.ap h41).test (h39.ap h43)).imp (h41.test h43)))).and h132
    let h134 := (Form.num.every (Form.num.every (((h21.ap h23).test (h21.ap h25)).imp (h23.test h25)))).and h133
    let h136 := h11.map Form.truth
    let h138 := h8.map h136
    let h140 := h5.map h138
    let h141 := h3.abstract h140 (h5.abstract h138 (h8.abstract h136 (h11.abstract Form.truth h134)))
    exact (h1.abstract (h3.map h140) h141)
  decide

theorem Gate.l_generated {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt Nat) varying) (wires (wires (fixedAt Type) varying) (wires (wires (fixedAt Point.{0}) varying) (wires (wires varying (wires varying varying)) (wires (wires (wires varying (fixedAt Prop)) varying) (fixedAt Prop))))))) e (fun M _ => @Etching.generated M) 400 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.obj
    let h2 := e.with (Form.num.map Form.obj)
    let h3 := Form.fam.map Form.obj
    let h4 := h2.with (Form.fam.map Form.obj)
    let h5 := Form.element.map Form.obj
    let h6 := h4.with (Form.element.map Form.obj)
    let h8 := Form.obj.map (Form.obj.map Form.obj)
    let h9 := h6.with (Form.obj.map (Form.obj.map Form.obj))
    let h10 := Form.obj.map Form.truth
    let h11 := h10.map Form.obj
    let h12 := h9.with ((Form.obj.map Form.truth).map Form.obj)
    let h13 := h12.with (Form.obj.map Form.truth)
    let h14 := h13.with Form.num
    let h15 := h10.here h12
    let h24 := Form.num.here h13
    let h25 := (((((((h1.here e).under h3).under h5).under h8).under h11).under h10).under Form.num).ap h24
    let h28 := h13.with Form.fam
    let h37 := ((((((h3.here h2).under h5).under h8).under h11).under h10).under Form.fam).ap (Form.fam.here h13)
    let h40 := h13.with Form.element
    let h48 := (((((h5.here h4).under h8).under h11).under h10).under Form.element).ap (Form.element.here h13)
    let h51 := h13.with Form.obj
    let h52 := h51.with Form.obj
    let h53 := h15.under Form.obj
    let h54 := h53.under Form.obj
    let h55 := Form.obj.here h13
    let h56 := h55.under Form.obj
    let h58 := Form.obj.here h51
    let h67 := h54.ap (((((((h8.here h6).under h11).under h10).under Form.obj).under Form.obj).ap h56).ap h58)
    let h72 := h13.with (Form.obj.map Form.truth)
    let h74 := h10.here h13
    let h76 := h72.with Form.obj
    let h78 := Form.obj.here h72
    let h80 := h15.under h10
    let h89 := h80.ap ((((h11.here h9).under h10).under h10).ap h74)
    let h90 := (Form.obj.every (((h74.under Form.obj).ap h78).imp ((h80.under Form.obj).ap h78))).imp h89
    let h95 := (h10.every (((Gate.l_narrow h72).ap h74).imp h90)).imp (Form.obj.every (h53.ap h55))
    let h96 := (Form.obj.every (Form.obj.every ((h54.ap h56).imp ((h54.ap h58).imp h67)))).imp h95
    let h97 := (Form.element.every ((h15.under Form.element).ap h48)).imp h96
    let h98 := (Form.fam.every ((h15.under Form.fam).ap h37)).imp h97
    let h101 := h11.abstract Form.truth (h10.every ((Form.num.every ((h15.under Form.num).ap h25)).imp h98))
    let h102 := h11.map Form.truth
    let h104 := h8.map h102
    let h106 := h5.map h104
    exact (h1.abstract (h3.map h106) (h3.abstract h106 (h5.abstract h104 (h8.abstract h102 h101))))
  decide

end
end Harmonics
