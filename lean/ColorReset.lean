import ColorBranches

namespace TreeColors
open Classical
noncomputable section
namespace Reset
open Vectors Lot

variable {d : Nat}
def plus (a b : Vec d) : Vec d := fun i => a i + b i
def empty : Vec d := fun _ => 0
def sumOf : List (Vec d) → Vec d
  | [] => empty
  | x::l => plus x (sumOf l)
def back (k) (a : Vec d) := ∀ i, 2^k ∣ a i
def free (k) (l : List (Vec d)) :=
  ∀ s : List (Vec d), s.Sublist l → s ≠ [] → ¬back k (sumOf s)

def read (d : Nat) : Nat → Nat → Nat → Prop
  | 0,t,u => u = t+1
  | r+1,t,u => ∃ (l : List (Vec d)) (a : Vec d),
      free t l ∧ ¬free t (a::l) ∧
      Rewrite.Path (fun i j => read d r (i+1) j) (l.length+1) t u

def last (n) := peak (read n n n)

end Reset

def fiftyThirdEntry := Reset.last fiftySecondEntry

namespace Reset
open Vectors Lot
variable {d : Nat}
def axis (i : Fin d) : Vec d := fun j => if j=i then 1 else 0
def norm (v : Vec d) := sum (List.finRange d) v

theorem unique {l : List (Fin d)} (h : l.Nodup) (i : Fin d) :
    sum l (axis i) = if i ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [sum]
  | cons j l ih =>
    have t := List.nodup_cons.mp h
    rw [sumStep,ih t.2,axis]
    simp only [List.mem_cons]
    split <;> split <;> split <;> grind

theorem mass (i : Fin d) : norm (axis i) = 1 := by
  rw [norm,unique (List.nodup_finRange _),ite_eq_left (List.mem_finRange i)]

theorem normAdd (a b : Vec d) : norm (plus a b) = norm a + norm b := sumAdd ..
theorem zeroNorm : norm (empty (d:=d)) = 0 := by
  unfold norm empty
  rw [Wire.const,Nat.mul_zero]

theorem take {v : Vec d} {i} (h : 0 < v i) : ∃ u, v = plus u (axis i) := by
  refine ⟨fun j => if j=i then v j-1 else v j,?_⟩
  funext j
  by_cases e : j = i
  · subst j;simp [plus,axis];omega
  simp [plus,axis,e]

def batch (d) := (List.finRange d).map axis

theorem across (i : Fin d) : sumOf (batch d) i = 1 := by
  have e (l : List (Fin d)) : sumOf (l.map axis) i = sum l (axis i) := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.map_cons,sumOf,plus,ih,sumStep];simp [axis,eq_comm]
  exact (e (List.finRange d)).trans (mass i)

def batches (d : Nat) : Nat → List (Vec d)
  | 0 => []
  | k+1 => batch d ++ batches d k

theorem together (l s : List (Vec d)) : sumOf (l++s) = plus (sumOf l) (sumOf s) := by
  induction l with
  | nil => funext;simp [sumOf,plus,empty]
  | cons a l ih =>
    rw [List.cons_append,sumOf,ih,sumOf]
    funext;simp [plus,Nat.add_assoc]

theorem counted (d k) : (batches d k).length = d*k ∧
    (∀ i, sumOf (batches d k) i = k) ∧ ∀ v ∈ batches d k, ∃ i, v i = 1 := by
  induction k with
  | zero => simp [batches,sumOf,empty]
  | succ k ih =>
    rw [batches,List.length_append,ih.1,together]
    refine ⟨by simp [batch,Nat.mul_succ,Nat.add_comm],?_,?_⟩
    · intro i;rw [plus,ih.2.1,across,Nat.add_comm]
    intro v h
    rcases List.mem_append.mp h with a|a
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
      exact ⟨i,by simp [axis]⟩
    exact ih.2.2 v a

theorem smaller {s l : List (Vec d)} (e : s.Sublist l) (i) : sumOf s i ≤ sumOf l i := by
  induction e with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left ..)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

theorem long (d t) : free t (batches d (2^t-1)) := by
  rintro (_|⟨v,l⟩) e p q
  · contradiction
  obtain ⟨_,u,g⟩ := counted d (2^t-1)
  obtain ⟨i,f⟩ := g _ (e.subset List.mem_cons_self)
  have r := smaller e i
  rw [u] at r
  have a : 0 < sumOf (v::l) i := by rw [sumOf,plus,f];omega
  have b := Nat.le_of_dvd a (q i)
  omega

theorem final (t) (l : List (Vec d)) : ¬free t (empty::l) := by
  intro h
  apply h [empty] (List.Sublist.cons_cons _ (List.nil_sublist _)) (by simp)
  intro i
  exact Nat.dvd_zero _

end Reset

end
end TreeColors
