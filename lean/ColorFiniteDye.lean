import ColorDeal

namespace TreeColors
open Classical
noncomputable section
namespace FiniteDye
open Alphabet Ramsey

def marks (C : Paint) : Rate := fun i =>
  if h : ∃ w, encode w = i then C (choose h) else 0

theorem lookup (C : Paint) (w) : marks C (encode w) = C w := by
  have u : ∃ v, encode v = encode w := ⟨w,rfl⟩
  rw [marks,dite_eq_left u,inj (choose_spec u)]

def Bad (n : Nat) (V : Nat → Paint → Prop) (M : Nat) :=
  ∃ C, (∀ w, C w < n) ∧ ¬V M C

def Prefix (n : Nat) (V : Nat → Paint → Prop) (k) (x : Rate) :=
  ∃ M ≥ k, ∃ C, (∀ w, C w < n) ∧ ¬V M C ∧ Agree k x (marks C)

theorem menu {n} (h : 0 < n) (V) : Menus (Prefix n V) := by
  constructor
  · rintro i j x y l g ⟨M,b,C,u,w,t⟩
    exact ⟨M,by omega,C,u,w,fun r a => (g r a).symm.trans (t r (by omega))⟩
  intro i
  refine ⟨List.range n,?_⟩
  rintro k x l ⟨M,b,C,u,w,t⟩
  rw [List.mem_range,t _ l,marks]
  split
  · exact u _
  exact h

theorem eventual {n} (h : 0 < n) (V : Nat → Paint → Prop)
    (lim : ∀ C : Paint, (∀ w, C w < n) → ∃ b, ∃ W : List Word,
      ∀ M ≥ b, ∀ D : Paint, (∀ w ∈ W, C w = D w) → V M D)
    (base : Bad n V 0) : Peak (Bad n V) (peak (Bad n V)) := by
  have stop : ¬∀ j, ∃ N ≥ j, Bad n V N := by
    intro u
    have many (j) : ∃ k ≥ j, ∃ x, Prefix n V k x := by
      obtain ⟨k,a,C,b,v⟩ := u j
      exact ⟨k,a,marks C,k,Nat.le_refl _,C,b,v,fun _ _ => rfl⟩
    obtain ⟨x,t⟩ := compactPlay (menu h V) many
    have bound (w) : x (encode w) < n := by
      obtain ⟨_,_,C,a,_,e⟩ := t (encode w+1)
      rw [e _ (Nat.lt_succ_self _),lookup]
      exact a w
    obtain ⟨b,W,d⟩ := lim (fun w => x (encode w)) bound
    obtain ⟨z,r⟩ := Machine.boundOn W (fun w k => encode w = k)
      (fun _ _ _ a c => a.symm.trans c)
    obtain ⟨M,y,D,_,v,e⟩ := t (b+z+1)
    apply v (d M (by omega) D _)
    intro w g
    have l := r w g _ rfl
    exact (e _ (by omega : encode w < b+z+1)).trans (lookup D w)
  obtain ⟨j,b⟩ := Classical.not_forall.mp stop
  exact hasPeak (b:=j) (fun N a => Nat.le_of_not_ge (fun v => b ⟨N,v,a⟩)) ⟨0,base⟩

end FiniteDye

end
end TreeColors
