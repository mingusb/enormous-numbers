import TreeColors
import RankRayoModel

/-!
# Comparing the tree game with the existing benchmark

Only this file imports the benchmark. The argument is uniform in the
symbol cutoff and uses the same type of small branching as ZFSet.{0}.
-/

namespace Completion.Protection.Direct.Compact.Certification.GameComparison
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
def fits (p : RayoForm) (k : ℕ) (s : Scene) (ρ : Assignment) : Prop :=
  ∀ i, occurs p i → i < k ∧ ρ i = collapse (s i)

lemma extend {p : RayoForm} {k : ℕ} {s : Scene} {ρ : Assignment}
    (a : fits (.ex p) k s ρ) (x : Tree) :
    fits p (k+1) (TreeColors.add x s) (bindSet (collapse x) ρ) := by
  intro i h
  cases i with
  | zero => exact ⟨Nat.succ_pos _,rfl⟩
  | succ i =>
    obtain ⟨l,v⟩ := a i h
    exact ⟨Nat.succ_lt_succ l,v⟩

theorem invariant (p : RayoForm) {d k : ℕ} {s t : Scene} {ρ σ : Assignment}
    (room : symbols p ≤ d) (eq : color d k s = color d k t)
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
    rw [symbols] at room
    exact not_congr (ih (by omega) eq a b)
  | conj p q ih iq =>
    rw [symbols] at room
    exact and_congr
      (ih (by omega) eq (fun i h => a i (.inl h)) (fun i h => b i (.inl h)))
      (iq (by omega) eq (fun i h => a i (.inr h)) (fun i h => b i (.inr h)))
  | ex p ih =>
    rw [symbols] at room
    cases d with
    | zero => omega
    | succ d =>
      have l : symbols p ≤ d := by omega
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
theorem freshNext {b d n : ℕ} (h : namedUnder mathlibSets b n) (room : b ≤ d+1) :
    TreeColors.fresh (d+1) (n+1) := by
  obtain ⟨p,⟨size,free⟩,names⟩ := h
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
  have truth := (invariant p (by omega) play.symm hs ht).mp ok
  have val : collapse y = zfNumeral n := only _ truth
  have cell := congrFun (congrFun (sameBoard play) 0) 1
  have sameEdge : edge y (stair i) ↔ edge (stair n) (stair (n+1)) :=
    Iff.of_eq (congrArg Prod.snd cell)
  rw [edgeMem,edgeMem,val,stairValue,stairValue,stairValue] at sameEdge
  obtain ⟨m,l,u⟩ := (smaller _ _).mp (sameEdge.mpr (numeralMem _ _ (by omega)))
  have e := zfNumeralInjective u
  omega

/-- Uniform comparison. Every sufficiently large game has a discovery
at the first integer beyond all names in the shorter formal language. -/
theorem comparison (b d : ℕ) (big : 10 < b) (room : b ≤ d) :
    2^rayoAt mathlibSets b ≤ TreeColors.mask d := by
  let a := languagePool mathlibSets b
  have seen : expressed a 0 := (inLanguage _ _ _).mpr (namesZero b big)
  have top : expressed a (recordBits a) := (actualMaximum a ⟨0,seen⟩).1
  have h := (inLanguage mathlibSets b _).mp top
  cases d with
  | zero => omega
  | succ d => exact TreeColors.bitBound (freshNext h room)

set_option exponentiation.threshold 600

theorem enoughMoves : 10^100 ≤ 2^512 := by decide +kernel

/-- Keeping the two parameters abstract avoids trying to evaluate a power
with a symbolic, noncomputable exponent during kernel conversion. -/
def beats (r e : ℕ) := 2^r ≤ e

theorem strict (r e : ℕ) (h : beats r e) : r < e := Nat.lt_of_lt_of_le Nat.lt_two_pow_self h

theorem lower (b d : ℕ) (h : 10 < b) (l : b ≤ d) :
    beats (rayoAt mathlibSets b) (TreeColors.mask d) :=
  comparison b d h l

theorem strongScore : beats rayoBits TreeColors.entry :=
  lower (10^100) (2^512) (by decide) enoughMoves

theorem victory : rayoBits < TreeColors.entry :=
  strict _ _ strongScore

theorem unpack (r e : ℕ) (h : beats r e) : 2^r ≤ e := h

theorem exponential : 2^rayoBits ≤ TreeColors.entry :=
  unpack _ _ strongScore

end
end Completion.Protection.Direct.Compact.Certification.GameComparison
