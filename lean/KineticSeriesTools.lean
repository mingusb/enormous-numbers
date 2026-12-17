import KineticFractions

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

def integerSum (l : List Int) := l.sum
def integerPower (x : Int) (k : Nat) := x^k

theorem Built.int_sum : Built (integerSum) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h3 := (h1.list).arr h1
    let h4 := h3.here
    let h5 := Area.int.localize h3.plus
    let h14 := (Area.int.localize h5.plus).list
    let h15 := h14.here
    let h17 := (h4.down h5).down h14
    let h20 := (h5.here).down h14
    let h27 := ((Built.int_add.localize h14.plus).call h20).call (h17.call h15)
    let h30 := h5.every (h14.every ((h17.call (((Live.cons (Area.int.localize h14.plus)).call h20).call h15)).is h27))
    let h31 := ((h4.call (Live.nil h5)).is ((Built.sim_Int_ofNat.localize h3.plus).call (Live.nat 0 h3.plus))).and h30
    refine Live.close (Live.solve (h3.lam h31) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      induction l with
      | nil => exact b.symm
      | cons x l ih => unfold integerSum at *;rw [List.sum_cons,t,← ih]
    rintro rfl
    exact ⟨rfl,fun _ _ => List.sum_cons⟩
  decide

theorem Built.int_power : Built (integerPower) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr ((Area.nat.localize (fun _ : Unit => digit 0)).arr h1)
    let h6 := Area.int.localize h4.plus
    let h7 := h6.here
    let h8 := (h4.here).down h6
    let h14 := (Built.sim_Int_ofNat.localize h6.plus).call (Live.nat 1 h6.plus)
    let h17 := Area.nat.localize h6.plus
    let h18 := h17.here
    let h20 := h7.down h17
    let h21 := (h8.down h17).call h20
    let h29 := h17.every ((h21.call (h18.succ)).is (((Built.int_mul.localize h17.plus).call (h21.call h18)).call h20))
    refine Live.close (Live.solve (h4.lam ((h6.every (((h8.call h7).call (Live.nat 0 h6.plus)).is h14)).and (h6.every h29))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext x m
      induction m with
      | zero => exact (Int.pow_zero x).trans (b x).symm
      | succ m ih => unfold integerPower at *;rw [Int.pow_succ,t,← ih]
    rintro rfl
    exact ⟨fun x => Int.pow_zero x,fun x m => Int.pow_succ x m⟩
  decide

theorem Live.nodup {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.Nodup (A i)) (1000000*u0 + 1000000) := by
  apply Live.bump
  · let h3 := (zA.list).arr (Area.prop.localize e)
    let h4 := h3.here
    let h5 := zA.down h3
    let h9 := h5.down h5
    let h10 := h9.list
    let h11 := h10.here
    let h13 := (h4.down h5).down h10
    let h14 := h9.down h10
    let h16 := (h5.here).down h10
    let h25 := ((((Live.mem h14).call h11).call h16).neg).and (h13.call h11)
    let h28 := h5.every (h10.every ((h13.call (((Live.cons h14).call h16).call h11)).iff h25))
    refine Live.solve (h3.lam ((h4.call (Live.nil h5)).and h28)) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      apply propext
      induction l with
      | nil => exact iff_of_true List.nodup_nil b
      | cons x l ih => rw [List.nodup_cons,t,ih];rfl
    rintro rfl
    exact ⟨List.nodup_nil,fun _ _ => List.nodup_cons⟩
  omega

end
end Kinetic
