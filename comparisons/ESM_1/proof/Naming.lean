import ColorTypes
set_option exponentiation.threshold 600
namespace Descriptive
variable {n : ℕ}
noncomputable section
open Classical GameComparison TreeColors

/-- Quantifier rank places no restriction on the size of Boolean subformulas. -/
def qr : SetFormula → ℕ
  | .mem .. | .eq .. => 0
  | .neg p => qr p
  | .conj p q => max (qr p) (qr q)
  | .ex p => qr p + 1

def namedAt (d n : ℕ) : Prop :=
  ∃ p, qr p < d ∧ (∀ i, occurs p i ↔ i = 0) ∧ setNames p n

theorem rankInvariant (p : SetFormula) {d k : ℕ} {s t : Scene} {ρ σ : Assignment}
    (room : qr p ≤ d) (eq : color d k s = color d k t)
    (a : fits p k s ρ) (b : fits p k t σ) :
    satisfiesSet p ρ ↔ satisfiesSet p σ := by
  induction p generalizing d k s t ρ σ with
  | mem i j =>
    obtain ⟨li,si⟩ := a i (.inl rfl)
    obtain ⟨lj,sj⟩ := a j (.inr rfl)
    have cell := congrFun (congrFun (sameBoard eq) ⟨i,li⟩) ⟨j,lj⟩
    rw [satisfiesSet,satisfiesSet,si,sj,(b i (.inl rfl)).2,(b j (.inr rfl)).2,
      ←edgeMem,←edgeMem]
    exact Iff.of_eq (congrArg Prod.snd cell)
  | eq i j =>
    obtain ⟨li,si⟩ := a i (.inl rfl)
    obtain ⟨lj,sj⟩ := a j (.inr rfl)
    have cell := congrFun (congrFun (sameBoard eq) ⟨i,li⟩) ⟨j,lj⟩
    rw [satisfiesSet,satisfiesSet,si,sj,(b i (.inl rfl)).2,(b j (.inr rfl)).2,
      ←twinEq,←twinEq]
    exact Iff.of_eq (congrArg Prod.fst cell)
  | neg p ih =>
    rw [qr] at room
    exact not_congr (ih (by omega) eq a b)
  | conj p q ih iq =>
    rw [qr] at room
    exact and_congr
      (ih (by omega) eq (fun i h => a i (.inl h)) (fun i h => b i (.inl h)))
      (iq (by omega) eq (fun i h => a i (.inr h)) (fun i h => b i (.inr h)))
  | ex p ih =>
    rw [qr] at room
    cases d with
    | zero => omega
    | succ d =>
      have l : qr p ≤ d := by omega
      rw [satisfiesSet,satisfiesSet]
      constructor
      · rintro ⟨x,m⟩
        obtain ⟨u,rfl⟩ := onto x
        obtain ⟨v,e⟩ := reply eq u
        exact ⟨collapse v,(ih l e.symm (extend a u) (extend b v)).mp m⟩
      rintro ⟨y,m⟩
      obtain ⟨v,rfl⟩ := onto y
      obtain ⟨u,e⟩ := reply eq.symm v
      exact ⟨collapse u,(ih l e (extend a u) (extend b v)).mpr m⟩

/-- One extra move lets the player point inside the next staircase. -/
theorem namedBit {d n : ℕ} (h : namedAt (d+1) n) :
    TreeColors.fresh (d+1) (n+1) := by
  obtain ⟨p,size,free,names⟩ := h
  change setNames p n at names
  obtain ⟨⟨ρ,r,ok⟩,only⟩ := names
  intro i less same
  unfold shade at same
  obtain ⟨y,play⟩ := reply same.symm (stair n)
  let s := TreeColors.add (stair n) (fun _ => stair (n+1))
  let t := TreeColors.add y (fun _ => stair i)
  change color d 2 t = color d 2 s at play
  have hs : fits p 2 s ρ := by
    intro k used
    obtain rfl := (free k).mp used
    exact ⟨by decide,r.trans (stairValue n).symm⟩
  have ht : fits p 2 t (fun j => collapse (t j)) := by
    intro k used
    obtain rfl := (free k).mp used
    exact ⟨by decide,rfl⟩
  have truth := (rankInvariant p (by omega) play.symm hs ht).mp ok
  have val : collapse y = zfNumeral n := only _ truth
  have cell := congrFun (congrFun (sameBoard play) 0) 1
  have sameEdge : edge y (stair i) ↔ edge (stair n) (stair (n+1)) :=
    Iff.of_eq (congrArg Prod.snd cell)
  rw [edgeMem,edgeMem,val,stairValue,stairValue,stairValue] at sameEdge
  obtain ⟨m,l,u⟩ := (smaller _ _).mp (sameEdge.mpr (numeralMem _ _ (by omega)))
  have e := zfNumeralInjective u
  omega


theorem bitStrict {n d : ℕ} (h : fresh d (n+1)) : 2^(n+1) < mask d := by
  have stop : n+1 < limit d :=
    Nat.lt_of_not_ge (fun le => later (finalPrefix d) (n+1) le h)
  have a : fresh d 0 := by intro i l; omega
  have b : prefixSum d 1 = 1 := by
    rw [prefixSum, prefixSum, ite_eq_left a, Nat.pow_zero]
  have w := prefixGrows d (show 1 ≤ n+1 by omega)
  apply Nat.lt_of_lt_of_le _ (prefixGrows d (show (n+1)+1 ≤ limit d from stop))
  rw [prefixSum, ite_eq_left h]
  omega

theorem depthBit {d n : ℕ} (h : namedAt d n) : 2^(n+1) < mask d := by
  cases d with
  | zero => obtain ⟨p,z,_⟩ := h; omega
  | succ d => exact bitStrict (namedBit h)

def upper (d u : ℕ) := ∀ n, namedAt d n → n < u

theorem bounded (d : ℕ) : ∃ u, upper d u :=
  ⟨mask d,fun _ h => Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _)
    Nat.lt_two_pow_self) (depthBit h)⟩

/-- Least bound for the full fragment of bounded quantifier rank. -/
def bound (d : ℕ) := Nat.find (bounded d)

theorem bounds (d : ℕ) : upper d (bound d) := Nat.find_spec (bounded d)

theorem attained {d : ℕ} (h : 0 < bound d) : namedAt d (bound d-1) := by
  by_contra no
  have w : upper d (bound d-1) := by
    intro n hn
    have l := bounds d n hn
    by_contra e
    exact no ((show n = bound d-1 by omega) ▸ hn)
  have : bound d ≤ bound d-1 := Nat.find_min' (bounded d) w
  omega

theorem ceiling {d : ℕ} (h : 0 < bound d) : 2^(bound d) < mask d := by
  have u := depthBit (attained h)
  rwa [Nat.sub_add_cancel h] at u

end
end Descriptive


namespace Enormous
open Descriptive TreeColors
open TreeColors.PlotScale

noncomputable section

def Dmax : ℕ := 2^512
def rankLimit : ℕ := bound Dmax

theorem zeroNamed : namedAt Dmax 0 := by
  refine ⟨emptyFormula,by decide +kernel,?_,?_⟩
  · intro i
    change i+1=0 ∨ i+1=1 ↔ i=0
    omega
  refine ⟨⟨fun _ => ∅,rfl,?_⟩,?_⟩
  · change ¬ ∃ y : ZFSet.{0}, y ∈ (∅ : ZFSet.{0})
    exact fun ⟨y,v⟩ => ZFSet.notMem_empty y v
  intro ρ t
  change ¬ ∃ y, y ∈ ρ 0 at t
  exact (ZFSet.eq_empty _).mpr (fun y h => t ⟨y,h⟩)

theorem initialStrict : 2^rankLimit < depthMask :=
  ceiling (d:=Dmax) (bounds Dmax 0 zeroNamed)

theorem lampMask : 2^depthMask < Kinetic.pulse 5 :=
  Kinetic.shortRun Kinetic.Built.colorMask (by decide)

theorem shelf : 2^(2^rankLimit) < Kinetic.pulse 5 :=
  Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) initialStrict) lampMask

theorem triple : 2^(2^(2^rankLimit)) < Kinetic.pulse 6 :=
  Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) shelf) (Kinetic.gain 5)

theorem firstSize : 2^(2^(2^rankLimit)) < Sixteen.A 1 := by
  rw [Sixteen.index1]
  exact Nat.lt_of_lt_of_le triple (Kinetic.charged (by decide : 6 ≤ 64))

theorem allSizes (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 16) :
    2^(2^(2^rankLimit)) < Sixteen.A i := by
  rcases Nat.eq_or_lt_of_le lo with e|h
  · rw [←e]
    exact firstSize
  exact Nat.lt_trans firstSize (Sixteen.strict (by decide) h hi)

theorem allNames {n i : ℕ} (p : namedAt Dmax n) (lo : 1 ≤ i) (hi : i ≤ 16) :
    n < Sixteen.A i :=
  Nat.lt_trans (bounds Dmax n p) (Nat.lt_trans Nat.lt_two_pow_self
    (Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans Nat.lt_two_pow_self
      (allSizes i lo hi))))

end
end Enormous

#print axioms Enormous.allSizes
#print axioms Enormous.allNames

