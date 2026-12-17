import KineticWords

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field
def appendList (A : Type) (l r : List A) := l ++ r
theorem Live.append {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => appendList (A i)) (300000*(u0+1)) := by
  apply Live.bump
  · let h1 := zA.list
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h5 := zA.down h3
    let h6 := h5.list
    let h7 := h6.here
    let h16 := h5.down h5
    let h17 := h16.list
    let h19 := h16.down h17
    let h20 := h19.list
    let h21 := h20.here
    let h24 := ((h4.down h5).down h17).down h20
    let h29 := (Live.cons (h19.down h20)).call (((h5.here).down h17).down h20)
    let h30 := (h17.here).down h20
    let h39 := h17.every (h20.every (((h24.call (h29.call h30)).call h21).is (h29.call ((h24.call h30).call h21))))
    refine Live.solve (h3.lam ((h6.every ((((h4.down h6).call (Live.nil (h5.down h6))).call h7).is h7)).and (h5.every h39))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l r
      induction l with
      | nil => exact (b r).symm
      | cons x l ih => rw [t,← ih];rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  omega

theorem Live.map {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) {B : ι → Type} [∀ i, Code (B i)] {u1 : Nat} (zB : Zone e B u1) :
    Live e (fun i => @List.map (A i) (B i)) (300000*(u0+u1+1)) := by
  apply Live.bump
  · let h5 := (zA.arr zB).arr ((zA.list).arr (zB.list))
    let h7 := zA.down h5
    let h8 := zB.down h5
    let h9 := h7.arr h8
    let h10 := h9.here
    let h11 := (h5.here).down h9
    let h13 := h7.down h9
    let h16 := h8.down h9
    let h21 := h13.down h13
    let h22 := h21.list
    let h23 := h22.here
    let h27 := (h10.down h13).down h22
    let h28 := ((h11.down h13).down h22).call h27
    let h31 := (h13.here).down h22
    let h41 := ((Live.cons ((h16.down h13).down h22)).call (h27.call h31)).call (h28.call h23)
    let h45 := h9.every (h13.every (h22.every ((h28.call (((Live.cons (h21.down h22)).call h31).call h23)).is h41)))
    refine Live.solve (h5.lam ((h9.every (((h11.call h10).call (Live.nil h13)).is (Live.nil h16))).and h45)) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext m l
      induction l with
      | nil => exact (b m).symm
      | cons x l ih => rw [t,← ih];exact List.map_cons
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => List.map_cons⟩
  omega

theorem Live.flatMap {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) {B : ι → Type} [∀ i, Code (B i)] {u1 : Nat} (zB : Zone e B u1) :
    Live e (fun i => @List.flatMap (A i) (B i)) (5000000*(u0+u1+1)) := by
  apply Live.bump
  · let h1 := zB.list
    let h5 := (zA.arr h1).arr ((zA.list).arr h1)
    let h7 := zA.down h5
    let h8 := zB.down h5
    let h10 := h7.arr (h8.list)
    let h11 := h10.here
    let h12 := (h5.here).down h10
    let h14 := h7.down h10
    let h17 := h8.down h10
    let h22 := h14.down h14
    let h23 := h22.list
    let h24 := h23.here
    let h28 := (h11.down h14).down h23
    let h29 := ((h12.down h14).down h23).call h28
    let h32 := (h14.here).down h23
    let h42 := ((Live.append ((h17.down h14).down h23)).call (h28.call h32)).call (h29.call h24)
    let h46 := h10.every (h14.every (h23.every ((h29.call (((Live.cons (h22.down h23)).call h32).call h24)).is h42)))
    refine Live.solve (h5.lam ((h10.every (((h12.call h11).call (Live.nil h14)).is (Live.nil h17))).and h46)) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext m l
      induction l with
      | nil => exact (b m).symm
      | cons x l ih => rw [t,← ih];exact List.flatMap_cons
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => List.flatMap_cons⟩
  omega

theorem Live.foldr {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) {B : ι → Type} [∀ i, Code (B i)] {u1 : Nat} (zB : Zone e B u1) :
    Live e (fun i => @List.foldr (A i) (B i)) (300000*(u0+u1+1)) := by
  apply Live.bump
  · let h6 := (zA.arr (zB.arr zB)).arr (zB.arr ((zA.list).arr zB))
    let h8 := zA.down h6
    let h9 := zB.down h6
    let h11 := h8.arr (h9.arr h9)
    let h13 := h9.down h11
    let h14 := h13.here
    let h16 := ((h6.here).down h11).down h13
    let h17 := (h11.here).down h13
    let h21 := (h8.down h11).down h13
    let h28 := h21.down h21
    let h29 := h28.list
    let h30 := h29.here
    let h34 := (h17.down h21).down h29
    let h38 := (((h16.down h21).down h29).call h34).call ((h14.down h21).down h29)
    let h41 := (h21.here).down h29
    let h48 := (h38.call (((Live.cons (h28.down h29)).call h41).call h30)).is ((h34.call h41).call (h38.call h30))
    let h52 := h11.every (h13.every (h21.every (h29.every h48)))
    refine Live.solve (h6.lam ((h11.every (h13.every ((((h16.call h17).call h14).call (Live.nil h21)).is h14))).and h52)) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext m v l
      induction l with
      | nil => exact (b m v).symm
      | cons x l ih => rw [t,← ih];exact List.foldr_cons
    rintro rfl
    exact ⟨fun _ _ => rfl,fun _ _ _ _ => List.foldr_cons⟩
  omega

theorem Live.replicate {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.replicate (A i)) (300000*(u0+1)) := by
  apply Live.bump
  · let h4 := (Area.nat.localize e).arr (zA.arr (zA.list))
    let h5 := h4.here
    let h6 := zA.down h4
    let h15 := h6.every ((((h5.down h6).call (Live.nat 0 h6.plus)).call (h6.here)).is (Live.nil (h6.down h6)))
    let h16 := Area.nat.localize h4.plus
    let h18 := h6.down h16
    let h19 := h18.here
    let h21 := (h5.down h16).down h18
    let h22 := (h16.here).down h18
    let h31 := ((Live.cons (h18.down h18)).call h19).call ((h21.call h22).call h19)
    refine Live.solve (h4.lam (h15.and (h16.every (h18.every (((h21.call (h22.succ)).call h19).is h31))))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext n x
      induction n with
      | zero => exact (b x).symm
      | succ n ih => rw [t,← ih];exact List.replicate_succ
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => List.replicate_succ⟩
  omega

theorem Built.range : Built (@List.range) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.list)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h10 := h7.here
    let h11 := h4.down h7
    let h14 := Area.nat.localize h7.plus
    let h22 := ((Live.append h14).call (h11.call h10)).call (((Live.cons h14).call h10).call (Live.nil h14))
    let h25 := ((h4.call (Live.nat 0 h3.plus)).is (Live.nil h7)).and (h7.every ((h11.call (h10.succ)).is h22))
    refine Live.close (Live.solve (h3.lam h25) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext n
      induction n with
      | zero => exact List.range_zero.trans b.symm
      | succ n ih => rw [t,← ih];exact List.range_succ
    rintro rfl
    exact ⟨List.range_zero,fun _ => List.range_succ⟩
  decide

end
end Kinetic
