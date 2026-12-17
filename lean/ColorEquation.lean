import ColorIdentity

namespace TreeColors
open Classical
noncomputable section
namespace Identity
open Rewrite

def narrow (D : Book) (b : Nat) (x y : Item) :=
  Apply D x y ∧ degree x ≤ b ∧ degree y ≤ b

def near (D : Book) (b : Nat) (x y : Item) :=
  ∃ k, Path (Both (narrow D b)) k x y

variable {b : Nat} {D : Book} {x y z : Item}

theorem eye {L} (p : Makes D b L) (f)
    (h : ∀ x y, narrow D b x y → f x = f y) : L f = 0 := by
  induction p with
  | zero => rfl
  | atom a u v => simp [diff,h _ _ ⟨a,u,v⟩]
  | lin c _ _ r t => simp [r,t]

theorem splice (a : narrow D b x y) : near D b x z ↔ near D b y z :=
  ⟨fun ⟨_,p⟩ => ⟨_,.via (.inr a) p⟩,fun ⟨_,p⟩ => ⟨_,.via (.inl a) p⟩⟩

theorem equivalence : Makes D b (diff x z) ↔ near D b x z := by
  constructor
  · intro h
    let f (a) : Int := if near D b a z then 1 else 0
    have u : near D b z z := ⟨0,.stay⟩
    have t := eye h f (by intro a d e;simp only [f,splice e])
    apply Classical.byContradiction
    intro v
    simp [diff,f,u,v] at t
  rintro ⟨_,p⟩
  induction p with
  | stay =>
    have u (a) : diff a a = (fun _ => 0) := by funext;simp [diff]
    rw [u];exact .zero
  | @via k a r t g _ ih =>
    rcases g with ⟨h,u,v⟩|⟨h,u,v⟩
    · have e : diff a t = (fun f => 1*diff a r f + diff r t f) := by
        funext;unfold diff;omega
      rw [e];exact .lin 1 (.atom h u v) ih
    have e : diff a t = (fun f => (-1)*diff r a f + diff r t f) := by
      funext;unfold diff;omega
    rw [e];exact .lin (-1) (.atom h u v) ih

theorem directed (d : Deterministic (Apply D)) (e : Terminal (Apply D) z)
    (h : Makes D b (diff x z)) : ∃ k, Path (narrow D b) k x z := by
  obtain ⟨_,p⟩ := equivalence.mp h
  clear h
  induction p with
  | stay => exact ⟨_,.stay⟩
  | via a _ ih =>
    obtain ⟨_,t⟩ := ih e
    rcases a with v|v
    · exact ⟨_,.via v t⟩
    cases t with
    | stay => exact False.elim (e _ v.1)
    | via s g =>
      obtain rfl := d v.1 s.1
      exact ⟨_,g⟩

theorem toll (d : Deterministic (Apply D)) (e : Terminal (Apply D) z)
    {k} (p : Path (Apply D) k x y) (q : ∃ a, Apply D y a)
    (h : Makes D b (diff x z)) : degree y ≤ b := by
  obtain ⟨j,v⟩ := directed d e h
  clear h
  induction p generalizing j with
  | stay =>
    cases v with
    | stay => exact False.elim (e _ (choose_spec q))
    | via s _ => exact s.2.1
  | via a _ ih =>
    cases v with
    | stay => exact False.elim (e _ a)
    | via s g =>
      obtain rfl := d a s.1
      exact ih q _ g

end Identity

end
end TreeColors
