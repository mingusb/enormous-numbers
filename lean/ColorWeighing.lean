import ColorScripts

/-! A weight may be placed on either pan, or it may be left unused.
The list of outcomes retains multiplicities until the counting argument. -/
namespace TreeColors
noncomputable section
namespace Scales

def values : List Nat → List Int
  | [] => [0]
  | w::l =>
    let s := values l
    (s.map (fun x : Int => x-w)) ++ s ++ (s.map (fun x : Int => x+w))

def measures (n : Nat) (l : List Nat) :=
  ∀ x : Int, -(n:Int) ≤ x → x ≤ n → x ∈ values l

def possible (n k) := ∃ l : List Nat, l.length ≤ k ∧ measures n l

def radius : Nat → Nat
  | 0 => 0
  | k+1 => 3*radius k + 1

def weights : Nat → List Nat
  | 0 => []
  | k+1 => (2*radius k + 1)::weights k

theorem len (k) : (weights k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [weights,List.length_cons,ih]

theorem outcomes (l) : (values l).length = 3^l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [values,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega

theorem necessary {n k} (p : possible n k) : 2*n+1 ≤ 3^k := by
  obtain ⟨l,m,h⟩ := p
  let g := fun i : Nat => (i:Int)-n
  let a := (List.range (2*n+1)).map g
  have nd : a.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro i j t
    change g i ≠ g j
    unfold g
    omega
  have s : a ⊆ values l := by
    intro x t
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp t
    have u := List.mem_range.mp r
    apply h <;> unfold g <;> omega
  have v := nd.length_le_of_subset s
  unfold a at v
  rw [List.length_map,List.length_range,outcomes] at v
  exact Nat.le_trans v (Nat.pow_le_pow_right (by decide) m)

theorem full (k) : measures (radius k) (weights k) := by
  induction k with
  | zero =>
    intro x l h
    simp only [radius] at l h
    rw [show x = 0 by omega]
    exact List.mem_cons_self
  | succ k ih =>
    intro x l h
    rw [radius] at l h
    rw [weights,values]
    by_cases b : (radius k:Int) < x
    · apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨x-↑(2*radius k+1:Nat),ih _ (by omega) (by omega),by omega⟩
    apply List.mem_append.mpr
    left
    by_cases r : x < -(radius k:Int)
    · apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨x+↑(2*radius k+1:Nat),ih _ (by omega) (by omega),by omega⟩
    exact List.mem_append.mpr (.inr (ih _ (by omega) (by omega)))

theorem triple (k) : 2*radius k + 1 = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [radius,Nat.pow_succ,← ih];omega

theorem sharp {n k} : possible n k ↔ 2*n+1 ≤ 3^k := by
  refine ⟨necessary,?_⟩
  intro h
  have e := triple k
  exact ⟨weights k,Nat.le_of_eq (len k),fun x a b => full k x (by omega) (by omega)⟩

open Desk Cmd

def enough (f n k) := ∀ m, Spectrum f n m → possible m k
def price (f n) := minimum (enough f n)

theorem optimal (f n) :
    enough f n (price f n) ∧ ∀ k, enough f n k → price f n ≤ k := by
  obtain ⟨b,h⟩ := bounded f n
  apply minimumSpec
  refine ⟨2*b,?_⟩
  intro m l
  have r := h m l
  exact sharp.mpr (Nat.le_trans (by omega : 2*m+1 ≤ 2*b+1) (Nat.le_trans
    (Nat.lt_two_pow_self (n:=2*b)) (Nat.pow_le_pow_left (by decide) _)))

theorem names {f n p v} (h : 256 ≤ n) (l : depth p ≤ n) (s : Solves f p n v) :
    Spectrum f n (4^v) := by
  let four := seq (raise inc) (raise inc)
  let g := fun x : Nat => x*4
  have a (x) : Solves f four x (g x) := by
    have r : Solves f four x (x*2*2) := .seq (timesTwo _ _) (timesTwo _ _)
    rw [Nat.mul_assoc] at r
    exact r
  let init := seq dup (.seq (.call (.seq reset inc)) swap)
  let finish := seq (.loop (body four)) del
  have d : depth (seq init finish) ≤ 32 := by decide
  have u : Run f init [v] [v,1] := .seq .dup (.seq (.call (.seq .reset .inc)) .swap)
  have y : Run f finish [v,1] [repeatOp g v 1] := .seq (cycling a _ _) .del
  have t (i) : repeatOp g i 1 = 4^i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [repeatOp,ih,Nat.pow_succ]
  rw [t] at y
  exact ⟨seq p (seq init finish),by change max (depth p) (depth (seq init finish))+1 ≤ 2*n;omega,
    .seq s (.seq u y)⟩

theorem strict : Summit.Lift price := by
  intro f n h p v l s
  have r := necessary ((optimal f n).1 _ (names h l s))
  apply Nat.lt_of_not_ge
  intro e
  have v' := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) e)
    (Nat.pow_le_pow_left (by decide : 3 ≤ 4) v)
  omega

end Scales

end
end TreeColors
