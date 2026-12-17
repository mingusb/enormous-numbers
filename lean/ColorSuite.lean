import ColorMass

/-! A single test suite must separate every pair of different functions
computed by total controllers within the given description budget. -/
namespace TreeColors
open Classical
noncomputable section
namespace Suite
open Query Scan Machine Lot

def Allowed (n : Nat) (f : Tape → Bool) := ∃ b, Size n b ∧ Computes n b f
def EnoughBits (n k : Nat) := ∀ f, Allowed n f → Uniform f k
def horizon (n : Nat) := minimum (EnoughBits n)

def front (b : Bool) (x : Tape) : Tape
  | 0 => b
  | i+1 => x i

def inputs : Nat → List Tape
  | 0 => [Blank]
  | k+1 => (inputs k).map (front false) ++ (inputs k).map (front true)

def Bad (n : Nat) (l : List Tape) :=
  ∃ f g, Allowed n f ∧ Allowed n g ∧ f ≠ g ∧ ∀ x ∈ l, f x = g x

def Enough (n t : Nat) :=
  let D := inputs (horizon n)
  2 * mass D t (Bad n) ≤ D.length ^ t

def needed (n : Nat) := minimum (Enough n)

end Suite

def nineteenthEntry := Suite.needed eighteenthEntry

namespace Suite
open Query Scan Machine Lot

theorem uniformBox {n b f} (t : Computes n b f) : ∃ k, Uniform f k := by
  apply uniform
  obtain ⟨s,_,w⟩ := t
  intro x
  obtain ⟨k,e⟩ := pointwise (w x)
  exact ⟨k,fun y h => uniqueWalk (e y h) (w y)⟩

theorem computesUnique {n b f g} (a : Computes n b f) (z : Computes n b g) :
    f = g := by
  obtain ⟨s,p,e⟩ := a
  obtain ⟨t,q,d⟩ := z
  obtain rfl := Machine.unique p q
  exact funext (fun x => uniqueWalk (e x) (d x))

theorem universal (n) : EnoughBits n (horizon n) := by
  let L := Machine.pool n
  let B := L.flatMap (fun p => L.flatMap (fun e =>
    L.flatMap (fun q => L.map (Box.mk p e q))))
  let P := fun b k => ∃ f, Computes n b f ∧ k = minimum (Uniform f)
  have single (b i j) : P b i → P b j → i = j := by
    rintro ⟨f,p,rfl⟩ ⟨g,q,rfl⟩
    rw [computesUnique p q]
  obtain ⟨m,u⟩ := boundOn B P single
  suffices EnoughBits n m from (minimumSpec (P:=EnoughBits n) ⟨m,this⟩).1
  rintro f ⟨b,⟨a,c⟩,v⟩
  have t : b ∈ B :=
    List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩
  have r := u b t _ ⟨f,v,rfl⟩
  exact fun x y e => (minimumSpec (uniformBox v)).1 x y (fun i g => e i (Nat.lt_of_lt_of_le g r))

theorem length (k) : (inputs k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [inputs,List.length_append,List.length_map,List.length_map,ih,
      Nat.pow_succ,Nat.mul_two]

theorem sampleOf (k) (x : Tape) : ∃ y ∈ inputs k, Agree k x y := by
  induction k generalizing x with
  | zero => exact ⟨_,List.mem_cons_self,fun _ p => False.elim (Nat.not_lt_zero _ p)⟩
  | succ k ih =>
    obtain ⟨y,h,e⟩ := ih (fun i => x (i+1))
    refine ⟨front (x 0) y,?_,?_⟩
    · rw [inputs]
      cases x 0
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨y,h,rfl⟩)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨y,h,rfl⟩)
    rintro (_|i) p
    · rfl
    exact e _ (Nat.lt_of_succ_lt_succ p)

theorem success (n) : Enough n (needed n) ∧ ∀ t, Enough n t → needed n ≤ t := by
  apply minimumSpec
  let D := inputs (horizon n)
  have p : 0 < D.length := by unfold D; rw [length]; exact Nat.pow_pos (by decide)
  refine ⟨_,half D p ?_⟩
  rintro l ⟨f,g,a,b,h,t⟩
  apply Classical.byContradiction
  intro q
  apply h
  funext x
  obtain ⟨y,d,z⟩ := sampleOf (horizon n) x
  have m : y ∈ l := Classical.byContradiction (fun e => q ⟨y,d,e⟩)
  exact (universal n _ a _ _ z).trans ((t y m).trans (universal n _ b _ _ z).symm)

end Suite

end
end TreeColors
