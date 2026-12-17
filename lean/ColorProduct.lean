import ColorMatrix

namespace TreeColors
noncomputable section
namespace Vanish
open MatchBox

def From (S ms : List Matrix) := ∀ m ∈ ms, m ∈ S

theorem produce {D x} (n : Nat) (p : Legal D x) (ne : x ≠ []) :
    ∃ ms, From (palette n D) ms ∧ ms.length = x.length ∧
      ∀ v, applyAll ms v = coded n x (v.1-v.2.1) := by
  induction x with
  | nil => exact False.elim (ne rfl)
  | cons a x ih =>
    obtain ⟨m,q⟩ := tailLegal p
    by_cases e : x = []
    · subst x
      refine ⟨[gate n a],?_,rfl,test _ _⟩
      intro z l
      rw [List.mem_singleton.mp l]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    obtain ⟨ms,t,r,h⟩ := ih q e
    refine ⟨normal n a::ms,List.forall_mem_cons.mpr
      ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩),t⟩,
      by simp [r],?_⟩
    intro v
    change act (normal n a) (applyAll ms v) = _
    rw [h,encode]

theorem kill {D k} (n : Nat) (p : Match D k) : Mortal (palette n D) (k+1) := by
  obtain ⟨x,l,rfl,ne,h⟩ := p
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨ms,t,r,v⟩ := produce n l ne
  refine ⟨gate n a::ms,by simp [r],List.forall_mem_cons.mpr
    ⟨List.mem_append_right _ (List.mem_map.mpr ⟨a,l a m,rfl⟩),t⟩,?_⟩
  intro u
  change act (gate n a) (applyAll ms u) = _
  rw [v,test]
  simp [coded,h]

theorem validStrings {n D x} (h : MatchBox.Budget n D) (p : Legal D x) :
    Good n (top x) ∧ Good n (bot x) := by
  constructor <;> intro a m <;> obtain ⟨q,b,t⟩ := List.mem_flatMap.mp m
  · exact (h.2 q (p q b)).1.2.2 _ t
  exact (h.2 q (p q b)).2.2.2 _ t

/-- The image of (1,0,0) before a first test and after the last test
in a product with no shorter match. -/
def Alive (n : Nat) (D : List Pair) (b : Nat) (v : Column) :=
  (∃ r : Int, r ≠ 0 ∧ v = (r,0,0)) ∨
  ∃ x t, Legal D x ∧ x ≠ [] ∧ x.length ≤ b ∧ t ≠ 0 ∧ v = coded n x t

theorem unequal {n D b v} (h : MatchBox.Budget n D) (e : Alive n D b v)
    (q : ∀ k ≤ b, ¬ Match D k) : v.1 ≠ v.2.1 := by
  rcases e with ⟨r,m,rfl⟩|⟨x,t,l,a,c,y,rfl⟩
  · exact m
  intro z
  change (number n (top x) : Int)*t = (number n (bot x) : Int)*t at z
  have f := Int.eq_of_mul_eq_mul_right y z
  obtain ⟨u,v⟩ := validStrings h l
  exact q x.length c ⟨x,l,rfl,a,unique u v (Int.ofNat_inj.mp f)⟩

theorem extend {n D b v} {p : Pair} (m : p ∈ D) (e : Alive n D b v) :
    Alive n D (b+1) (act (normal n p) v) := by
  rcases e with ⟨r,t,rfl⟩|⟨x,t,l,a,c,y,rfl⟩
  · have w : width n p.1 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < n+7))
    exact .inl ⟨_,Int.mul_ne_zero (Int.ofNat_ne_zero.mpr w) t,by simp [act,normal,dot]⟩
  exact .inr ⟨p::x,t,List.forall_mem_cons.mpr ⟨m,l⟩,List.cons_ne_nil _ _,
    Nat.succ_le_succ c,y,encode p x t⟩

theorem survive {n D ms} (h : MatchBox.Budget n D) (p : From (palette n D) ms)
    (q : ∀ k < ms.length, ¬ Match D k) :
    Alive n D ms.length (applyAll ms (1,0,0)) := by
  induction ms with
  | nil => exact .inl ⟨1,by decide,rfl⟩
  | cons m ms ih =>
    obtain ⟨b,l⟩ := List.forall_mem_cons.mp p
    have e := ih l (fun k t => q k (Nat.lt_succ_of_lt t))
    rcases List.mem_append.mp b with f|f <;> obtain ⟨a,m,rfl⟩ := List.mem_map.mp f
    · exact extend m e
    let v := applyAll ms (1,0,0)
    have u : v.1 ≠ v.2.1 := unequal h e (fun k t => q k (Nat.lt_succ_of_le t))
    exact .inr ⟨[a],v.1-v.2.1,fun _ w => (List.mem_singleton.mp w).symm ▸ m,
      by simp,Nat.succ_pos _,by omega,test _ _ _⟩

theorem decode {n D k} (h : MatchBox.Budget n D) (p : Mortal (palette n D) k) :
    ∃ j < k, Match D j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨ms,rfl,l,z⟩ := p
  have e := survive h l (fun j a b => no ⟨j,a,b⟩)
  rw [z] at e
  rcases e with ⟨r,m,f⟩|⟨x,t,_,_,_,y,g⟩
  · exact m (Prod.mk.inj f).1.symm
  exact y (Prod.mk.inj (Prod.mk.inj g).2).2.symm

theorem exactCost {n D k} (p : MatchBox.First n D k) :
    First n (palette n D) (k+1) := by
  refine ⟨budget p.1,kill n p.2.1,?_⟩
  intro j t
  obtain ⟨i,l,q⟩ := decode p.1 t
  exact Nat.lt_of_le_of_lt (p.2.2 _ q) l

theorem reduction {n} : MatchBox.size n < size n := by
  obtain ⟨D,p⟩ := (MatchBox.attained n).1
  exact (attained n).2 _ ⟨_,exactCost p⟩

end Vanish

theorem twentyThirdLarge : 256 ≤ twentyThirdEntry :=
  Nat.le_trans twentySecondLarge (Nat.le_of_lt twentyThirdWins)

namespace PlotScale
theorem twentyFourthJump : unit twentyThirdEntry < twentyFourthEntry :=
  Nat.lt_trans (Duet.Engine.lower (Nat.le_trans (by decide : 4 ≤ 256) twentyThirdLarge))
    (Nat.lt_trans MatchBox.reduction Vanish.reduction)
end PlotScale

theorem twentyFourthWins : twentyThirdEntry < twentyFourthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentyThirdLarge)) PlotScale.twentyFourthJump


end
end TreeColors
