import KineticOptions

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.decideProp {ι : Sort v} {e : ι → Signal} {p : ι → Prop} [∀ i, Decidable (p i)]
    {n : Nat} (h : Live e p n) : Live e (fun i => decide (p i)) (2*n+47) := by
  have t := h.ite (Built.b1.localize e) (Built.b0.localize e)
  apply (Live.congr t ?_).bump (by omega)
  intro i
  by_cases w : p i <;> simp [w]

def sumList (l : List Nat) := l.sum

theorem Live.flatten {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.flatten (A i)) (10000000*u0 + 10000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h3 := (h1.list).arr h1
    let h4 := h3.here
    let h5 := zA.down h3
    let h6 := h5.list
    let h12 := h5.down h6
    let h14 := (h12.list).list
    let h15 := h14.here
    let h17 := (h4.down h6).down h14
    let h18 := h12.down h14
    let h21 := (h6.here).down h14
    let h28 := ((Live.append h18).call h21).call (h17.call h15)
    let h31 := h6.every (h14.every ((h17.call (((Live.cons (h18.list)).call h21).call h15)).is h28))
    refine Live.solve (h3.lam (((h4.call (Live.nil h6)).is (Live.nil h5)).and h31)) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      induction l with
      | nil => exact b.symm
      | cons x l ih => rw [List.flatten_cons,t,← ih];rfl
    rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩
  omega

theorem Live.filter {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.filter (A i)) (1000000*u0 + 1000000) := by
  apply Live.bump
  · let h3 := zA.list
    let h5 := (zA.arr (Area.bool.localize e)).arr (h3.arr h3)
    let h7 := zA.down h5
    let h9 := h7.arr (Area.bool.localize h5.plus)
    let h10 := h9.here
    let h11 := (h5.here).down h9
    let h13 := h7.down h9
    let h14 := Live.nil h13
    let h19 := h13.down h13
    let h20 := h19.list
    let h21 := h20.here
    let h25 := (h10.down h13).down h20
    let h26 := ((h11.down h13).down h20).call h25
    let h29 := (h13.here).down h20
    let h30 := (Live.cons (h19.down h20)).call h29
    let h36 := h26.call h21
    let h39 := (h26.call (h30.call h21)).is (((h25.call h29).is (Built.b1.localize h20.plus)).ite (h30.call h36) h36)
    refine Live.solve (h5.lam ((h9.every (((h11.call h10).call h14).is h14)).and (h9.every (h13.every (h20.every h39))))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext p l
      induction l with
      | nil => exact (b p).symm
      | cons x l ih => rw [List.filter_cons,t,← ih]
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => List.filter_cons⟩
  omega

theorem Built.sum : Built (sumList) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (h1.list).arr h1
    let h4 := h3.here
    let h5 := Area.nat.localize h3.plus
    let h12 := (Area.nat.localize h5.plus).list
    let h13 := h12.here
    let h15 := (h4.down h5).down h12
    let h18 := (h5.here).down h12
    let h25 := ((Built.add.localize h12.plus).call h18).call (h15.call h13)
    let h28 := h5.every (h12.every ((h15.call (((Live.cons (Area.nat.localize h12.plus)).call h18).call h13)).is h25))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nil h5)).is (Live.nat 0 h3.plus)).and h28)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      induction l with
      | nil => exact b.symm
      | cons x l ih => unfold sumList at *;rw [List.sum_cons,t,← ih];rfl
    rintro rfl
    exact ⟨rfl,fun _ _ => List.sum_cons⟩
  decide

end
end Kinetic
