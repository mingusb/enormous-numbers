import LampsNaming
import Language

/-! Tree representatives and finite assignments for set formulas. -/
namespace Descriptive.GameComparison
open TreeColors
noncomputable section

def present : Tree → PSet.{0}
  | ⟨a,f⟩ => ⟨a,fun i => present (f i)⟩

def build : PSet.{0} → Tree
  | ⟨a,f⟩ => ⟨a,fun i => build (f i)⟩

theorem back (x : PSet.{0}) : present (build x) = x := by
  induction x with
  | mk a f ih => simp [build,present,ih]

def collapse (t : Tree) := ZFSet.mk (present t)

theorem onto (x : ZFSet.{0}) : ∃ t, collapse t = x := by
  refine ⟨build x.out,?_⟩
  rw [collapse,back,ZFSet.mk_out]

lemma paired (x y : Tree) : twin x y ↔ PSet.Equiv (present x) (present y) := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with
    | mk b g =>
      rw [twin,present,present,PSet.Equiv]
      simp only [ih]

theorem twinEq (x y : Tree) : twin x y ↔ collapse x = collapse y := by
  rw [paired]
  exact ⟨fun h => Quotient.sound h,fun h => Quotient.exact h⟩

theorem edgeMem (x y : Tree) : edge x y ↔ collapse x ∈ collapse y := by
  cases y with
  | mk b g =>
    rw [collapse,collapse,ZFSet.mk_mem_iff,present]
    change (∃ i, twin x (g i)) ↔ ∃ i, PSet.Equiv (present x) (present (g i))
    simp only [paired]

theorem smaller (x : ZFSet.{0}) (n : ℕ) :
    x ∈ zfNumeral n ↔ ∃ i < n, x = zfNumeral i := by
  induction n with
  | zero => simp [zfNumeral]
  | succ n ih =>
    rw [zfNumeral,ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (eq|⟨i,l,eq⟩)
      · exact ⟨n,by omega,eq⟩
      exact ⟨i,by omega,eq⟩
    rintro ⟨i,l,eq⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt
    · exact .inl eq
    exact .inr ⟨i,lt,eq⟩

theorem stairValue (n : ℕ) : collapse (stair n) = zfNumeral n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply ZFSet.ext
    intro x
    obtain ⟨t,rfl⟩ := onto x
    rw [←edgeMem,smaller,edge,stair]
    change (∃ i : Fin n, twin t (stair i.val)) ↔ _
    constructor
    · rintro ⟨i,l⟩
      exact ⟨i.val,i.isLt,((twinEq _ _).mp l).trans (ih _ i.isLt)⟩
    rintro ⟨i,l,h⟩
    exact ⟨⟨i,l⟩,(twinEq _ _).mpr (h.trans (ih _ l).symm)⟩

/-- Only the free coordinates of a formula need to be present. -/
def fits (p : SetFormula) (k : ℕ) (s : Scene) (ρ : Assignment) : Prop :=
  ∀ i, occurs p i → i < k ∧ ρ i = collapse (s i)

lemma extend {p : SetFormula} {k : ℕ} {s : Scene} {ρ : Assignment}
    (a : fits (.ex p) k s ρ) (x : Tree) :
    fits p (k+1) (TreeColors.add x s) (bindSet (collapse x) ρ) := by
  intro i h
  cases i with
  | zero => exact ⟨Nat.succ_pos _,rfl⟩
  | succ i =>
    obtain ⟨l,v⟩ := a i h
    exact ⟨Nat.succ_lt_succ l,v⟩

end
end Descriptive.GameComparison

