import EtchingProbes

namespace Etching
open Classical Kinetic
noncomputable section
namespace Fits
variable {M : Type 2} {s : Frame M} (a : Fits s)
include a

theorem take {P : Signal → Prop} {Q : M → Prop} (h : ∀ x, P x ↔ Q (showIn s x)) :
    showIn s (takeOne P) = s.select Q := by
  have t (x) : (P x ∧ ∀ y, P y → x = y) ↔
      (Q (showIn s x) ∧ ∀ y, Q y → showIn s x = y) := by
    refine and_congr (h x) (a.every (fun y => ?_))
    rw [h,a.sameIn]
  have g := a.some (p:=fun x => P x ∧ ∀ y, P y → x = y)
    (q:=fun x => Q x ∧ ∀ y, Q y → x = y) t
  rw [takeOne,Frame.select,Frame.singleOr]
  split
  · rename_i b
    rw [dite_eq_left (g.mp b)]
    exact ((t _).mp (choose_spec b)).2 _ (choose_spec (g.mp b)).1
  rename_i b
  rw [dite_eq_right (mt g.mpr b),a.numeral]

theorem scalar (x) : value x = s.count (showIn s x) := by
  have r (n) : digit n = x ↔ s.dig n = showIn s x := by rw [← a.numeral,a.sameIn]
  have t (n) : digit n = x ↔ (s.dig n = showIn s x ∧ ∀ m, s.dig m = showIn s x → n = m) :=
    ⟨fun e => ⟨(r n).mp e,fun m q => digitEq.mp (e.trans ((r m).mpr q).symm)⟩,
     fun l => (r n).mpr l.1⟩
  have g := exists_congr t
  rw [value,Frame.count,Frame.singleOr]
  split
  · rename_i p
    rw [dite_eq_left (g.mp p)]
    exact digitEq.mp ((choose_spec p).trans ((t _).mpr (choose_spec (g.mp p))).symm)
  rename_i p
  rw [dite_eq_right (mt g.mpr p)]

theorem leftSide (w) : showIn s (left w) = s.fst (showIn s w) := by
  apply a.take
  intro x
  apply a.some
  intro y
  rw [← a.joined,a.sameIn]

theorem rightSide (w) : showIn s (right w) = s.snd (showIn s w) := by
  apply a.take
  intro x
  apply a.some
  intro y
  rw [← a.joined,a.sameIn]

theorem lookup (w x) :
    showIn s (look w x) = s.read (showIn s w) (showIn s x) := by
  apply a.take
  intro y
  rw [a.inside,a.joined]

theorem cross (x) : showIn s (tokens x) = s.bundle (showIn s x) := by
  apply a.portMap
  intro t
  constructor
  · rintro ⟨A,b,q,rfl⟩
    exact ⟨⟨A,b⟩,(a.label A).symm.trans (congrArg _ q),(a.item A b).symm⟩
  rintro ⟨⟨A,b⟩,u,v⟩
  exact ⟨A,b,a.sameIn.mp ((a.label _).trans u),a.sameIn.mp ((a.item _ _).trans v)⟩

theorem numSet : showIn s numbers = s.nats := by
  have h : port (fun x => ∃ n, digit n = x) = numbers := by
    rw [numbers]
    apply portOn
    intro x
    exact ⟨fun ⟨n,e⟩ => ⟨⟨n⟩,e⟩,fun ⟨n,e⟩ => ⟨n.down,e⟩⟩
  rw [← h]
  apply a.portMap
  exact fun _ => exists_congr (fun _ => by rw [← a.numeral,a.sameIn])

theorem labelSet : showIn s labels = s.small := by
  have h : port (fun x => ∃ A, tag A = x) = labels :=
    portOn (f:=tag) (fun _ => Iff.rfl)
  rw [← h]
  apply a.portMap
  exact fun _ => exists_congr (fun _ => by rw [← a.label,a.sameIn])

theorem mark {p q : Prop} [Decidable q] (r : p ↔ q) :
    showIn s (flag p) = (if q then s.dig 1 else s.dig 0) := by
  rw [flag]
  by_cases h : p
  · rw [ite_eq_left h,ite_eq_left (r.mp h),a.numeral]
  rw [ite_eq_right h,ite_eq_right (mt r.mpr h),a.numeral]

end Fits

end
end Etching
