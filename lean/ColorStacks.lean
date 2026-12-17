import ColorDictionary

namespace TreeColors
open Classical
noncomputable section
namespace Stacks
open Alphabet Stone

/-- A letter is an absolute position and a positive height. -/
def unpack (a : Nat) : Nat × Nat :=
  if h : ∃ z : Nat × Nat, pair z.1 z.2 = a then choose h else (0,0)

theorem packed (i j) : unpack (pair i j) = (i,j) := by
  have h : ∃ z : Nat × Nat, pair z.1 z.2 = pair i j := ⟨(i,j),rfl⟩
  rw [unpack,dite_eq_left h]
  obtain ⟨a,b⟩ := pairInj (choose_spec h)
  exact Prod.ext a b

inductive Spaced : Nat → Word → Prop
  | nil {t} : Spaced t []
  | cons {t i h w} : t ≤ i → 0 < h → Spaced (i+1) w → Spaced t (pair i h :: w)

def high : Word → Nat
  | [] => 0
  | x::w => max (unpack x).2 (high w)

def edge : Word → Nat
  | [] => 0
  | x::w => max (unpack x).1 (edge w)

def block (k t : Nat) (w : Word) := Spaced t w ∧ high w = k

def raise (w : Word) := w.map fun a => pair (unpack a).1 ((unpack a).2 + 1)

def fall (w : Word) := w.flatMap fun a =>
  if (unpack a).2 ≤ 1 then [] else [pair (unpack a).1 ((unpack a).2 - 1)]

def Stay (k : Nat) (P : Point) := Pure P ∧ ∀ t, P (block k t)

theorem Spaced.relax {t u w} (v : Spaced t w) (l : u ≤ t) : Spaced u w := by
  cases v with
  | nil => exact .nil
  | cons a b c => exact .cons (Nat.le_trans l a) b c

theorem Spaced.right {t w} (u : Spaced t w) (h : 0 < high w) : t ≤ edge w := by
  cases u with
  | nil => contradiction
  | cons a _ _ => rw [edge,packed]; exact Nat.le_trans a (Nat.le_max_left ..)

theorem Spaced.after {t w z} (u : Spaced t w) (v : Spaced (max t (edge w+1)) z) :
    Spaced t (w++z) := by
  induction u with
  | nil => exact v.relax (Nat.le_max_left ..)
  | @cons t i h w a b u ih =>
    apply Spaced.cons a b
    apply ih
    rw [edge,packed] at v
    exact v.relax (by simp only;omega)

theorem combine (w z) : high (w++z) = max (high w) (high z) := by
  induction w with
  | nil => simp [high]
  | cons a w ih => simp only [List.cons_append,high,ih,Nat.max_assoc]

theorem Spaced.raised {t w} (u : Spaced t w) :
    Spaced t (raise w) ∧ fall (raise w) = w ∧ max 1 (high (raise w)) = high w + 1 := by
  induction u with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons t i h w a b v ih =>
    rw [show raise (pair i h :: w) = pair i (h+1) :: raise w by simp [raise,packed]]
    refine ⟨.cons a (by omega) ih.1,?_,?_⟩
    · have e : fall (raise w) = w := ih.2.1
      unfold fall at e ⊢
      simp [packed,e,Nat.ne_of_gt b]
    simp only [high,packed]
    have l := ih.2.2
    omega

theorem lift {k t w} (v : block k (t+1) w) :
    ∃ z, block (k+1) t z ∧ fall z = w := by
  obtain ⟨a,b,c⟩ := v.1.raised
  refine ⟨pair t 1 :: raise w,⟨.cons (Nat.le_refl _) (by decide) a,?_⟩,?_⟩
  · rw [high,packed,← v.2];exact c
  unfold fall at *
  simpa [packed] using b

theorem product {i j P Q} (p : Stay i P) (q : Stay j Q) : Stay (max i j) (prod P Q) := by
  refine ⟨p.1.prod q.1,fun t => p.1.up (p.2 t) ?_⟩
  intro x a
  apply q.1.up (q.2 (max t (edge x+1)))
  intro y b
  exact ⟨a.1.after b.1,by rw [combine,a.2,b.2]⟩

theorem downMul (P Q : Point) :
    fold fall (prod P Q) = prod (fold fall P) (fold fall Q) := by
  funext p
  simp only [fold,prod,fall,Function.comp_def,List.flatMap_append]

theorem lifted {k P} (p : Stay k P) :
    ∃ U, Stay (k+1) U ∧ fold fall U = P := by
  let F : Point := fun r => ∃ t q, P q ∧ r = fun z => block (k+1) t z ∧ q (fall z)
  have fin (l) (h : ∀ r ∈ l, F r) :
      ∃ (u : Nat) (q : Test), P q ∧ ∀ z, block (k+1) u z → q (fall z) → allOf l z := by
    induction l with
    | nil => exact ⟨0,_,p.2 0,fun _ _ _ => by simp [allOf]⟩
    | cons r l ih =>
      obtain ⟨u,q,a,b⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
      obtain ⟨t,s,v,rfl⟩ := h r List.mem_cons_self
      refine ⟨max t u,_,p.1.meet v a,fun z e w => List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
      · exact ⟨⟨e.1.relax (Nat.le_max_left ..),e.2⟩,w.1⟩
      exact b z ⟨e.1.relax (Nat.le_max_right ..),e.2⟩ w.2
  have j : jointly F := by
    intro l h
    obtain ⟨u,q,a,b⟩ := fin l h
    obtain ⟨x,r,t⟩ := p.1.some (p.1.meet (p.2 (u+1)) a)
    obtain ⟨z,e,rfl⟩ := lift r
    exact ⟨z,b z e t⟩
  obtain ⟨U,u,g⟩ := extend j
  have y (t) {q} (a : P q) : U (fun z => block (k+1) t z ∧ q (fall z)) :=
    g ⟨t,q,a,rfl⟩
  refine ⟨U,⟨u,fun t => u.up (y t (p.2 0)) (fun _ h => h.1)⟩,?_⟩
  exact (p.1.eq (imagePure u fall) (fun _ h => u.up (y 0 h) (fun _ v => v.2))).symm

end Stacks

end
end TreeColors
