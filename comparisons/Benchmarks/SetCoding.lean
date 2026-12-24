import SetMoves
/-! Equivalence of the set formula and the blank-tape last-exit definition.
The construction of a trace uses all natural times, including for divergent machines. -/
namespace SetCoding
open Descriptive Descriptive.GameComparison TreeNumber BeepName
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Dovetail BoardTransfer.Frame BlogExample

open Completion.Protection.Direct.Compact.Certification (rayoBits)
attribute [local irreducible] Descriptive.zfNumeral
variable {M : Machine} {T : Tape} {L H : Col}

theorem inRange (hm : M ∈ tables 1000) (t : ℕ) : (history M t).state < 1000 := by
  unfold BoardTransfer.Frame.history
  cases e : run ⟨M,[]⟩ t with
  | none => exact Nat.zero_lt_succ _
  | some h => exact (BeaverOrder.sim hm (by decide) 0 t h e).2

def record (M : Machine) : Tape :=
  ⟨marks fun t => (history M t).live = true,graph fun t => (history M t).state,
    marks fun t => (history M t).read = true,dots fun t k => (history M t).left k = true,
    dots fun t k => (history M t).right k = true⟩

theorem recordTotal (hm : M ∈ tables 1000) : Total W (record M).q := by
  unfold Total
  rw [forNat]
  intro t
  exact ⟨_,low (inRange hm t),graphE.mpr rfl,fun _ _ h => graphE.mp h⟩
theorem recordShows (m : Machine) (t : ℕ) : Shows (record m) t (run ⟨m,[]⟩ t) :=
  ⟨markE,graphE.mpr rfl,markE,fun k => dotsE (P:=fun i j => (history m i).left j = true) (i:=t) (j:=k),
    fun k => dotsE (P:=fun i j => (history m i).right j = true) (i:=t) (j:=k)⟩

theorem allTimes (hm : M ∈ tables 1000) (enc : Encodes M L H) (total : Total W T.q) :
    ((N 0 ∈ T.a ∧ Blank T 0) ∧ Run T L H) ↔ ∀ t, Shows T t (run ⟨M,[]⟩ t) := by
  constructor
  · rintro ⟨start,_,steps⟩ t
    induction t with
    | zero => exact init.mp start
    | succ t ih => exact (step_exact enc total _ (inRange hm t) ih).mp (steps t)
  · intro h
    exact ⟨init.mpr (h 0),⟨enc.1,enc.2.1⟩,fun t =>
      (step_exact enc total _ (inRange hm t) (h t)).mpr (h (t+1))⟩

theorem onSignal (hm : M ∈ tables 1000) (total : Total W T.q)
    (a : ∀ t, Shows T t (run ⟨M,[]⟩ t)) (b : ℕ) (hb : b < 1000) (t : ℕ) :
    (N t ∈ T.a ∧ E T.q (N t) (N b)) ↔ signal (history M) b t := by
  apply and_congr (a t).1
  constructor
  · exact fun h => zfNumeralInjective (uniqueness total (ZFSet.mem_range_self t)
      (low (inRange hm t)) (low hb) (a t).2.1 h)
  · intro e
    rw [← e]
    exact (a t).2.1

theorem onExit (hm : M ∈ tables 1000) (total : Total W T.q)
    (a : ∀ t, Shows T t (run ⟨M,[]⟩ t)) (x : ℕ) :
    Exit T x ↔ ∃ b < 1000, ∃ t, last (history M) b t ∧ t+1 = x := by
  unfold Exit
  rw [exFin]
  constructor
  · rintro ⟨b,hb,t,e,live,no⟩
    refine ⟨b,hb,t,⟨(onSignal hm total a b hb t).mp live,?_⟩,(zfNumeralInjective e).symm⟩
    intro u hu
    exact Nat.le_of_not_gt fun h =>
      no u ((num_mem _ _).mpr h) ((onSignal hm total a b hb u).mpr hu)
  · rintro ⟨b,hb,t,⟨live,no⟩,rfl⟩
    refine ⟨b,hb,t,rfl,(onSignal hm total a b hb t).mpr live,?_⟩
    intro u h hu
    exact Nat.not_lt_of_ge (no u ((onSignal hm total a b hb u).mp hu)) ((num_mem _ _).mp h)

theorem runCoding : Cited.RunCoding := by
  intro k
  rw [decode]
  constructor
  · rintro ⟨T,total,start,⟨L,H,ok⟩,exit⟩
    obtain ⟨m,hm,enc⟩ := readTable ok.1.1 ok.1.2
    have a := (allTimes hm enc total).mp ⟨start,ok⟩
    exact ⟨m,hm,(onExit hm total a k).mp exit⟩
  · rintro ⟨m,hm,timing⟩
    obtain ⟨L,H,enc⟩ := encodeTable hm
    have h := recordTotal hm
    obtain ⟨s,ok⟩ := (allTimes hm enc h).mpr (recordShows m)
    exact ⟨record m,h,s,⟨L,H,ok⟩,(onExit hm h (recordShows m) k).mpr timing⟩

theorem rayoBBB : rayoBits > BBB 1000 := Cited.rayoBeep runCoding
#print axioms runCoding
#print axioms rayoBBB
#check rayoBBB

end
end SetCoding
