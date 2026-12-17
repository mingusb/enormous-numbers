import CensusPick

namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_tail {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) :
    Visible (F:=(arrows (series F) (series F))) e (fun M _ => @List.tail (F M)) 120 := by
  apply Visible.grow
  · let h1 := zF.list
    let h2 := h1.arrow h1
    let h3 := e.with (arrows (series F) (series F))
    let h4 := h2.last e
    let h5 := Visible.nil zF h3
    let h8 := h3.with F
    let h9 := h8.with (series F)
    let h14 := h1.last h8
    let h19 := zF.every (h1.every ((((h4.under zF).under h1).ap (((zF.last h3).under h1).cons h14)).test h14))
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

theorem Visible.l_append {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) :
    Visible (F:=(arrows (series F) (arrows (series F) (series F)))) e (fun M _ => @List.append (F M)) 120 := by
  apply Visible.grow
  · let h1 := zF.list
    let h3 := h1.arrow (h1.arrow h1)
    let h4 := e.with (arrows (series F) (arrows (series F) (series F)))
    let h6 := h3.last e
    let h10 := h1.last h4
    let h14 := h4.with F
    let h15 := h14.with (series F)
    let h16 := h15.with (series F)
    let h19 := ((h6.under zF).under h1).under h1
    let h22 := ((zF.last h4).under h1).under h1
    let h24 := (h1.last h14).under h1
    let h27 := h1.last h15
    let h35 := zF.every (h1.every (h1.every (((h19.ap (h22.cons h24)).ap h27).test (h22.cons ((h19.ap h24).ap h27)))))
    let h36 := (h1.every ((((h6.under h1).ap (Visible.nil zF (h4.with (series F)))).ap h10).test h10)).and h35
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

theorem Visible.l_map {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) {G : Type 2 → Type w} [Chart G] (zG : Domain G 16) :
    Visible (F:=(arrows (arrows F G) (arrows (series F) (series G)))) e (fun M _ => @List.map (F M) (G M)) 120 := by
  apply Visible.grow
  · let h1 := zF.arrow zG
    let h2 := zF.list
    let h5 := h1.arrow (h2.arrow (zG.list))
    let h6 := e.with (arrows (arrows F G) (arrows (series F) (series G)))
    let h7 := h6.with (arrows F G)
    let h9 := (h5.last e).under h1
    let h10 := h1.last h6
    let h17 := h7.with F
    let h18 := h17.with (series F)
    let h22 := (h10.under zF).under h2
    let h23 := ((h9.under zF).under h2).ap h22
    let h25 := (zF.last h7).under h2
    let h26 := h2.last h17
    let h35 := h1.every (zF.every (h2.every ((h23.ap (h25.cons h26)).test ((h22.ap h25).cons (h23.ap h26)))))
    refine h5.solve ((h1.every (((h9.ap h10).ap (Visible.nil zF h7)).test (Visible.nil zG h7))).and h35) ?_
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

theorem Visible.l_flatMap {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) {G : Type 2 → Type w} [Chart G] (zG : Domain G 16) :
    Visible (F:=(arrows (arrows F (series G)) (arrows (series F) (series G)))) e (fun M _ => @List.flatMap (F M) (G M)) 200 := by
  apply Visible.grow
  · let h1 := zG.list
    let h2 := zF.arrow h1
    let h3 := zF.list
    let h5 := h2.arrow (h3.arrow h1)
    let h6 := e.with (arrows (arrows F (series G)) (arrows (series F) (series G)))
    let h7 := h6.with (arrows F (series G))
    let h9 := (h5.last e).under h2
    let h10 := h2.last h6
    let h17 := h7.with F
    let h22 := (h10.under zF).under h3
    let h23 := ((h9.under zF).under h3).ap h22
    let h25 := (zF.last h7).under h3
    let h26 := h3.last h17
    let h34 := ((Visible.l_append (h17.with (series F)) (zG.fix (by decide))).ap (h22.ap h25)).ap (h23.ap h26)
    let h38 := h2.every (zF.every (h3.every ((h23.ap (h25.cons h26)).test h34)))
    refine h5.solve ((h2.every (((h9.ap h10).ap (Visible.nil zF h7)).test (Visible.nil zG h7))).and h38) ?_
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
end Census
