import HarmonicsPick

namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_tail {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) :
    Gate (F:=(wires (buses F) (buses F))) e (fun M _ => @List.tail (F M)) 210 := by
  apply Gate.grow
  · let h1 := zF.list
    let h2 := h1.map h1
    let h3 := e.with ((zF.list).map (zF.list))
    let h4 := h2.here e
    let h5 := Gate.nil zF h3
    let h8 := h3.with zF
    let h9 := h8.with (zF.list)
    let h14 := h1.here h8
    let h19 := zF.every (h1.every ((((h4.under zF).under h1).ap (((zF.here h3).under h1).cons h14)).test h14))
    refine h2.solve (((h4.ap h5).test h5).and h19) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext l
      cases l with
      | nil => exact a.symm
      | cons x l => exact (b x l).symm
    rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_append {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) :
    Gate (F:=(wires (buses F) (wires (buses F) (buses F)))) e (fun M _ => @List.append (F M)) 210 := by
  apply Gate.grow
  · let h1 := zF.list
    let h3 := h1.map (h1.map h1)
    let h4 := e.with ((zF.list).map ((zF.list).map (zF.list)))
    let h6 := h3.here e
    let h10 := h1.here h4
    let h14 := h4.with zF
    let h15 := h14.with (zF.list)
    let h16 := h15.with (zF.list)
    let h19 := ((h6.under zF).under h1).under h1
    let h22 := ((zF.here h4).under h1).under h1
    let h24 := (h1.here h14).under h1
    let h27 := h1.here h15
    let h35 := zF.every (h1.every (h1.every (((h19.ap (h22.cons h24)).ap h27).test (h22.cons ((h19.ap h24).ap h27)))))
    let h36 := (h1.every ((((h6.under h1).ap (Gate.nil zF (h4.with (zF.list)))).ap h10).test h10)).and h35
    refine h3.solve h36 ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext l r
      induction l with
      | nil => rw [a];rfl
      | cons x l ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  decide

theorem Gate.l_map {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) {G : Type 2 → Type w} [Pass G] (zG : Form G 16) :
    Gate (F:=(wires (wires F G) (wires (buses F) (buses G)))) e (fun M _ => @List.map (F M) (G M)) 210 := by
  apply Gate.grow
  · let h1 := zF.map zG
    let h2 := zF.list
    let h5 := h1.map (h2.map (zG.list))
    let h6 := e.with ((zF.map zG).map ((zF.list).map (zG.list)))
    let h7 := h6.with (zF.map zG)
    let h9 := (h5.here e).under h1
    let h10 := h1.here h6
    let h17 := h7.with zF
    let h18 := h17.with (zF.list)
    let h22 := (h10.under zF).under h2
    let h23 := ((h9.under zF).under h2).ap h22
    let h25 := (zF.here h7).under h2
    let h26 := h2.here h17
    let h35 := h1.every (zF.every (h2.every ((h23.ap (h25.cons h26)).test ((h22.ap h25).cons (h23.ap h26)))))
    refine h5.solve ((h1.every (((h9.ap h10).ap (Gate.nil zF h7)).test (Gate.nil zG h7))).and h35) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g l
      induction l with
      | nil => rw [a];rfl
      | cons x l ih => rw [b,← ih];rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  decide

theorem Gate.l_flatMap {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) {G : Type 2 → Type w} [Pass G] (zG : Form G 16) :
    Gate (F:=(wires (wires F (buses G)) (wires (buses F) (buses G)))) e (fun M _ => @List.flatMap (F M) (G M)) 416 := by
  apply Gate.grow
  · let h1 := zG.list
    let h2 := zF.map h1
    let h3 := zF.list
    let h5 := h2.map (h3.map h1)
    let h6 := e.with ((zF.map (zG.list)).map ((zF.list).map (zG.list)))
    let h7 := h6.with (zF.map (zG.list))
    let h9 := (h5.here e).under h2
    let h10 := h2.here h6
    let h17 := h7.with zF
    let h22 := (h10.under zF).under h3
    let h23 := ((h9.under zF).under h3).ap h22
    let h25 := (zF.here h7).under h3
    let h26 := h3.here h17
    let h34 := ((Gate.l_append (h17.with (zF.list)) (zG.fix (by decide))).ap (h22.ap h25)).ap (h23.ap h26)
    let h38 := h2.every (zF.every (h3.every ((h23.ap (h25.cons h26)).test h34)))
    refine h5.solve ((h2.every (((h9.ap h10).ap (Gate.nil zF h7)).test (Gate.nil zG h7))).and h38) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g l
      induction l with
      | nil => rw [a];rfl
      | cons x l ih => rw [b,← ih];rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  decide

end
end Harmonics
