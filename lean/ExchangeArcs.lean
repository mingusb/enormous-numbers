import ExchangeNet

namespace Exchanges
open Classical
noncomputable section

variable {r : Net}

theorem head (g : legal r) (b : List Nat) (j) (l) :
    arcs r b (j::l) = (b.filter (r j)).length + arcs r b l := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    rw [arcs,arcs,ih,List.filter_cons,List.filter_cons,g.2.1 i j]
    cases r j i <;> simp <;> omega

theorem reverse (g : legal r) (b l) : arcs r b l = arcs r l b := by
  induction b with
  | nil =>
    induction l with
    | nil => rfl
    | cons i l ih => simp [arcs,← ih]
  | cons i b ih => rw [arcs,head g l,ih]

theorem splitBy (r : Net) (a b) (test : Nat → Bool) :
    arcs r a b = arcs r (a.filter test) b + arcs r (a.filter fun i => !test i) b := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [arcs,ih,List.filter_cons,List.filter_cons]
    cases test i <;> simp [arcs] <;> omega

theorem vacant {a b : List Nat} (e : ∀ i ∈ a, ∀ j ∈ b, r i j = false) :
    arcs r a b = 0 := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    have t : b.filter (r i) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j d
      obtain ⟨m,h⟩ := List.mem_filter.mp d
      rw [e i List.mem_cons_self j m] at h
      contradiction
    rw [arcs,t,ih (fun j m => e _ (List.mem_cons_of_mem _ m))]
    rfl

theorem full {a b : List Nat} (e : ∀ i ∈ a, ∀ j ∈ b, r i j = true) :
    arcs r a b = a.length * b.length := by
  induction a with
  | nil => simp [arcs]
  | cons i a ih =>
    have u : b.filter (r i) = b := List.filter_eq_self.mpr (e i List.mem_cons_self)
    rw [arcs,u,ih (fun j m => e _ (List.mem_cons_of_mem _ m)),List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem ceiling (r : Net) {a b : List Nat} {d}
    (h : ∀ i ∈ a, (b.filter (r i)).length ≤ d) :
    arcs r a b ≤ a.length * d := by
  induction a with
  | nil => simp [arcs]
  | cons i a ih =>
    rw [arcs,List.length_cons,Nat.succ_mul,Nat.add_comm _ d]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun j k => h j (List.mem_cons_of_mem _ k))

theorem balance (l : List Nat) (p : Nat → Bool) :
    (l.filter p).length + (l.filter (fun i => !p i)).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases u : p i <;> simp [u] <;> omega

end
end Exchanges
