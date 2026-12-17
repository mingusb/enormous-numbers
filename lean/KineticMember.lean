import KineticLists

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field
def containsItem (A : Type) (l : List A) (x : A) := x ∈ l
theorem Live.length {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.length (A i)) (16*u0+2000) := by
  apply Live.bump
  · let h3 := (zA.list).arr (Area.nat.localize e)
    let h4 := h3.here
    let h5 := zA.down h3
    let h11 := h5.down h5
    let h12 := h11.list
    let h13 := h12.here
    let h15 := (h4.down h5).down h12
    let h24 := (h15.call (((Live.cons (h11.down h12)).call ((h5.here).down h12)).call h13)).is ((h15.call h13).succ)
    refine Live.solve (h3.lam (((h4.call (Live.nil h5)).is (Live.nat 0 h3.plus)).and (h5.every (h12.every h24)))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      induction l with
      | nil => exact b.symm
      | cons y l ih => rw [t,List.length_cons,ih]
    rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩
  omega

theorem Live.mem {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => containsItem (A i)) (35*u0+5000) := by
  apply Live.bump
  · let h4 := (zA.list).arr (zA.arr (Area.prop.localize e))
    let h6 := zA.down h4
    let h7 := h6.here
    let h8 := (h4.here).down h6
    let h9 := h6.down h6
    let h16 := h9.list
    let h18 := h9.down h16
    let h19 := h18.here
    let h21 := (h8.down h16).down h18
    let h25 := (h7.down h16).down h18
    let h27 := (h16.here).down h18
    let h34 := (h19.is h25).or ((h21.call h27).call h19)
    let h37 := h16.every (h18.every (((h21.call (((Live.cons (h18.down h18)).call h25).call h27)).call h19).is h34))
    refine Live.solve (h4.lam ((h6.every (((h8.call (Live.nil h9)).call h7).is (Live.no h6.plus))).and (h6.every h37))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l x
      induction l with
      | nil => exact (propext (List.mem_nil_iff _)).trans (b x).symm
      | cons y l ih => rw [t,← ih];exact propext List.mem_cons
    rintro rfl
    exact ⟨fun _ => propext (List.mem_nil_iff _),fun _ _ _ => propext List.mem_cons⟩
  omega

end
end Kinetic
