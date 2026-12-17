import KineticTrace

namespace Kinetic
open Classical
noncomputable section

universe u v
variable {ι : Sort u} {e : ι → Signal} {p q : ι → Prop} {n m : Nat}

theorem Tells.lit (a : Tells e p n) : Trace e (fun i => flag (p i)) n := a

theorem Tells.grow (h : Tells e p n) (w : n ≤ m) : Tells e p m := h.lit.grow w

theorem Tells.iff (a : Tells e p n) (b : ∀ i, p i ↔ q i) : Tells e q n :=
  a.lit.eq (fun i => congrArg _ (propext (b i)))

theorem Tells.pull {κ : Sort v} (h : Tells e p n) (u : κ → ι) :
    Tells (fun j => e (u j)) (fun j => p (u j)) n := h.lit.pull u

theorem Tells.neg (a : Tells e p n) : Tells e (fun i => ¬p i) (n+1) := by
  obtain ⟨f,d,u⟩ := a
  exact ⟨_,liftWire (H:=inverter) (by simp [unary]) d,fun i => by rw [inverter,u,onFlag]⟩

theorem Tells.both (a : Tells e p n) (b : Tells e q m) :
    Tells e (fun i => p i ∧ q i) (n+m+5) := by
  apply ((a.lit.pair b.lit).measure ((Trace.one e).pair (Trace.one e))).iff
  intro i
  rw [pairEq]
  exact and_congr (onFlag _) (onFlag _)

theorem Tells.any (a : Tells e p n) (b : Tells e q m) :
    Tells e (fun i => p i ∨ q i) (n+m+8) :=
  ((a.neg.both b.neg).neg.iff (fun _ => by grind)).grow (by omega)

theorem Tells.ifThen (a : Tells e p n) (b : Tells e q m) :
    Tells e (fun i => p i → q i) (n+m+9) :=
  (a.neg.any b).iff (fun _ => by grind) |>.grow (by omega)

theorem Tells.equiv (a : Tells e p n) (b : Tells e q m) :
    Tells e (fun i => p i ↔ q i) (n+m+1) :=
  (a.lit.measure b.lit).iff (fun _ => by rw [flagEq,eq_iff_iff])

theorem Tells.yes (e : ι → Signal) : Tells e (fun _ => True) 1 :=
  ((Trace.source e).measure (Trace.source e)).iff (fun _ => by simp)

theorem Tells.no (e : ι → Signal) : Tells e (fun _ => False) 2 :=
  (Tells.yes e).neg.iff (fun _ => by simp)

def vacant := bank (fun a : ULift.{1} Empty => nomatch a.down)

theorem noPort (P : Signal → Prop) : port P = vacant ↔ ¬ ∃ y, P y := by
  constructor
  · intro h
    unfold port at h
    split at h
    · rename_i a
      rintro ⟨y,q⟩
      obtain ⟨i,rfl⟩ := (choose_spec (choose_spec a) y).mp q
      obtain ⟨j,_⟩ := (bankEq.mp h).1 i
      exact nomatch j.down
    exact False.elim (show False from same.mp h)
  intro a
  apply portOn
  exact fun s => ⟨fun h => False.elim (a ⟨s,h⟩),fun ⟨i,_⟩ => nomatch i.down⟩

abbrev extend (e : ι → Signal) (a : PSigma (fun _ : ι => Signal)) :=
  pair (e a.1) a.2

theorem Tells.port {P : ι → Signal → Prop}
    (a : Tells (extend e) (fun z => P z.1 z.2) n) :
    Trace e (fun i => Kinetic.port (P i)) (n+1) := by
  obtain ⟨f,d,u⟩ := a
  refine ⟨_,liftWire (H:=collect) (by simp [unary]) d,?_⟩
  intro i
  unfold collect
  apply congrArg Kinetic.port
  funext y
  exact propext (by rw [u ⟨i,y⟩,onFlag])

theorem Trace.blank (e : ι → Signal) : Trace e (fun _ => vacant) 3 :=
  (Tells.port (P:=fun _ _ => False) (Tells.no (extend e))).eq
    (fun _ => (noPort _).mpr (by simp))

theorem Tells.somewhere {P : ι → Signal → Prop}
    (a : Tells (extend e) (fun z => P z.1 z.2) n) :
    Tells e (fun i => ∃ y, P i y) (n+6) :=
  ((Tells.port a).measure (Trace.blank e)).neg.iff (fun _ => by rw [noPort,not_not])

theorem Tells.throughout {P : ι → Signal → Prop}
    (a : Tells (extend e) (fun z => P z.1 z.2) n) :
    Tells e (fun i => ∀ y, P i y) (n+8) :=
  (Tells.somewhere (P:=fun i x => ¬ P i x) a.neg).neg.iff (fun _ => by simp)

end
end Kinetic
