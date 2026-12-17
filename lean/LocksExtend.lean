import LocksMatrix

namespace Locks
open Classical
noncomputable section

open Distances (Table Row extend twin impression)
variable {I : Type 5} {e : I → Object} {m n h : Nat} {a b : I → Table}

theorem access.add (u : access e m a n) :
    access (attach e row) (m+1) (fun j => extend (a j.1) j.2) (n+1) := by
  intro i z
  cases i with
  | zero => exact (current e row).raise (Nat.zero_le _)
  | succ i => exact (u _ (Nat.lt_of_succ_lt_succ z)).shift row

theorem access.wait (u : access e m a n) :
    access (attach e row) m (fun j => a j.1) (n+1) :=
  fun _ h => (u _ h).shift row

def covers (m h : Nat) (a b : Table) :=
  ∀ r, ∃ s, twin (m+1) h (extend a r) (extend b s)

theorem equivalent {a b : Table} :
    covers m h a b ∧ covers m h b a ↔ twin m (h+1) a b := by
  constructor
  · rintro ⟨u,v⟩
    change (fun s => ∃ r, impression (m+1) (extend a r) h = s) =
      (fun s => ∃ r, impression (m+1) (extend b r) h = s)
    funext t
    apply propext
    constructor
    · rintro ⟨r,rfl⟩
      obtain ⟨s,d⟩ := u r
      exact ⟨_,d.rev⟩
    rintro ⟨r,rfl⟩
    obtain ⟨s,d⟩ := v r
    exact ⟨_,d.rev⟩
  exact fun w => ⟨w.more,w.rev.more⟩

def depth (n m h : Nat) := n + 184*m + 33 + 200*h

def readable (h : Nat) :=
  ∀ ⦃I : Type 5⦄ ⦃e : I → Object⦄ ⦃m n⦄ ⦃a b : I → Table⦄, access e m a n → access e m b n →
    answers e (fun i => twin m h (a i) (b i)) (depth n m h)

theorem oneSide (d : readable h) (u : access e m a n) (v : access e m b n) :
    answers e (fun i => covers m h (a i) (b i)) (depth n m h + 199) := by
  have h₁ := d u.add.wait v.wait.add
  have e₀ := rowDomain.some (P:=fun p : I × Row => fun s =>
    twin (m+1) h (extend (a p.1) p.2) (extend (b p.1) s)) h₁
  exact (rowDomain.every (P:=fun i r => ∃ s, twin (m+1) h (extend (a i) r) (extend (b i) s)) e₀).raise
    (by unfold depth; omega)

theorem everyLayer (h) : readable h := by
  induction h with
  | zero =>
    intro I e m n a b p q
    exact baseCase p q
  | succ h ih =>
    intro I e m n a b p q
    exact (((oneSide ih p q).and (oneSide ih q p)).raise (by unfold depth; omega)).change
      (fun _ => equivalent)

end
end Locks
