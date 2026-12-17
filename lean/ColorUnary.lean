import ColorIntervals

namespace TreeColors
noncomputable section
namespace Intervals

def strip (n) := List.replicate n false

theorem stripSplit (a b : Nat) : strip (a+1+b) = strip a ++ false::strip b := by
  apply Eq.symm
  apply List.eq_replicate_iff.mpr
  constructor
  · simp [strip];omega
  intro x u
  simp only [strip,List.mem_append,List.mem_replicate,List.mem_cons] at u
  grind

theorem partition {k i j m} (h : 2^(k+1) ≤ i+1+j+1) (v : 2^(k+1) ≤ m+1) :
    ∃ p q, m = p+1+q ∧ Close k i p ∧ Close k j q := by
  rw [Nat.pow_succ] at h v
  have z : 0 < 2^k := Nat.pow_pos (by decide)
  by_cases a : i+1 < 2^k
  · refine ⟨i,m-(i+1),by omega,.inl rfl,.inr ?_⟩
    omega
  by_cases b : j+1 < 2^k
  · refine ⟨m-(j+1),j,by omega,.inr ?_,.inl rfl⟩
    omega
  exact ⟨2^k-1,m-2^k,by omega,.inr (by omega),.inr (by omega)⟩

theorem half {k}
    (ih : ∀ i j, Close k i j → same k (strip i) (strip j)) {n m}
    (u : 2^(k+1) ≤ n+1) (v : 2^(k+1) ≤ m+1) :
    answer (same k) (strip n) (strip m) := by
  intro l a r e
  have w := List.eq_replicate_iff.mp e.symm
  have t : n = l.length+1+r.length := by
    have h := w.1
    rw [List.length_append,List.length_cons] at h
    omega
  have i : l = strip l.length :=
    List.eq_replicate_iff.mpr ⟨rfl,fun x z => w.2 x (List.mem_append_left _ z)⟩
  have j : r = strip r.length :=
    List.eq_replicate_iff.mpr ⟨rfl,fun x z => w.2 x (List.mem_append_right _
      (List.mem_cons_of_mem _ z))⟩
  have d : a = false := w.2 _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨p,q,c,b,g⟩ := partition (i:=l.length) (j:=r.length) (by omega) v
  exact ⟨strip p,strip q,by rw [d,c,stripSplit],by rw [i];exact ih _ _ b,by rw [j];exact ih _ _ g⟩

theorem unary (k i j) (a : Close k i j) : same k (strip i) (strip j) := by
  induction k generalizing i j with
  | zero => trivial
  | succ k ih =>
    rcases a with rfl|⟨u,v⟩
    · exact reflexive _ _
    exact ⟨half ih u v,half ih v u⟩

theorem threshold (k i j) : same k (strip i) (strip j) ↔ Close k i j := by
  refine ⟨fun u => ?_,unary k i j⟩
  simpa only [strip,List.length_replicate] using lengths _ _ _ u

theorem weaken {x y k} (e : same (k+1) x y) : same k x y := by
  induction k generalizing x y with
  | zero => trivial
  | succ k ih =>
    have u {a b} (p : answer (same (k+1)) a b) : answer (same k) a b := by
      intro l a r e
      obtain ⟨u,v,t,x,y⟩ := p _ _ _ e
      exact ⟨u,v,t,ih x,ih y⟩
    exact ⟨u e.1,u e.2⟩

theorem snocHalf {k} (b : Bool)
    (ih : ∀ x y, same k x y → same k (x++[b]) (y++[b])) {x y : Bits}
    (t : same (k+1) x y) : answer (same k) (x++[b]) (y++[b]) := by
  intro l a r e
  have last (h : x = l) (v : [b] = a::r) :
      ∃ u w, y++[b] = u++a::w ∧ same k l u ∧ same k r w := by
    obtain ⟨rfl,rfl⟩ := List.cons.inj v
    exact ⟨y,[],rfl,h ▸ weaken t,reflexive ..⟩
  rcases List.append_eq_append_iff.mp e with ⟨u,s,p⟩|⟨u,s,p⟩
  · have z := congrArg List.length p
    simp only [List.length_cons,List.length_nil,List.length_append] at z
    obtain rfl : u = [] := List.length_eq_zero_iff.mp (by omega)
    exact last (by simpa using s.symm) p
  rcases List.append_eq_cons_iff.mp p.symm with ⟨rfl,v⟩|⟨w,rfl,rfl⟩
  · exact last (by simpa using s) v
  obtain ⟨u,v,p,e,g⟩ := t.1 _ _ _ s
  exact ⟨u,v++[b],by simp [p],e,ih _ _ g⟩

theorem snoc (b) (k) (x y : Bits) (t : same k x y) : same k (x++[b]) (y++[b]) := by
  induction k generalizing x y with
  | zero => trivial
  | succ k ih => exact ⟨snocHalf b ih t,snocHalf b ih ⟨t.2,t.1⟩⟩

end Intervals

end
end TreeColors
