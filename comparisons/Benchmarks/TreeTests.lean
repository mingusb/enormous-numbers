import TreeAddress
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops

abbrev clearAK (z : RAM) : RAM := {z with a:=0,k:=0}
theorem clearK {p : Nat} (op : opAt p = .data (.reg false 2))
    (ok : p+3 < 333) (j : opAt (p+1) = .jump (p+3)) (b : opAt (p+2) = .jump p)
    (z : RAM) : Run p z (p+3) {z with k:=0} := by
  induction h : z.k generalizing z with
  | zero =>
    rw [←h]
    exact (zero_k z op (by omega) h).trans (runJump j ok _)
  | succ n ih =>
    exact (dec_k z op (by omega) (by omega)).trans ((runJump b (by omega) _).trans
      (ih _ (by dsimp; omega)))

theorem unequal (z : RAM) : Proc 243 z true (clearAK z) := by
  induction h : z.a generalizing z with
  | zero =>
    have k := clearK (p:=246) rfl (by decide) rfl rfl z
    have a : {z with k:=0} = clearAK z := by unfold clearAK; rw [← h]
    rw [a] at k
    exact (zero_a z (p:=243) rfl (by decide) h).proc
      ((runJump (p:=244) (q:=246) rfl (by decide) _).proc (k.proc (procRet rfl _)))
  | succ n ih =>
    exact (dec_a z (p:=243) rfl (by decide) (by omega)).proc
      ((runJump (p:=245) (q:=243) rfl (by decide) _).proc (ih _ (by dsimp; omega)))

theorem testPair {p : Nat} (op : opAt p = .data (.reg false 0))
    (ok : p+5 < 333) (j : opAt (p+1) = .jump (p+5))
    (dc : opAt (p+2) = .data (.reg false 2))
    (ne : opAt (p+3) = .jump 243) (b : opAt (p+4) = .jump p)
    (f : Nat → Nat → Bool) (subs : ∀ a k, f (a+1) (k+1) = f a k)
    (nil : ∀ a, f (a+1) 0 = true)
    (base : ∀ z : RAM, z.a = 0 → Proc (p+5) z (f 0 z.k) (clearAK z))
    (z : RAM) : Proc p z (f z.a z.k) (clearAK z) := by
  induction h : z.a generalizing z with
  | zero =>
    exact (zero_a z op (by omega) h).proc ((runJump j ok _).proc (base z h))
  | succ n ih =>
    let y := {z with a:=z.a-1}
    have t := dec_a z op (by omega) (by omega)
    cases e : z.k with
    | zero =>
      rw [nil]
      exact t.proc ((zero_k y dc (by omega) e).proc
        ((runJump ne (by decide) _).proc (unequal _)))
    | succ k =>
      rw [subs]
      let w := {y with k:=y.k-1}
      have r := ih w (by simp [w,y,h])
      rw [show w.k=k by simp [w,y,e]] at r
      exact t.proc ((dec_k y dc (by omega) (by change z.k>0; omega)).proc
        ((runJump b (by omega) _).proc r))

theorem matchPair (z : RAM) : Proc 236 z (decide (z.a ≠ z.k)) (clearAK z) := by
  refine testPair (p:=236) rfl (by decide) rfl rfl rfl rfl (fun a k => decide (a ≠ k))
    (by simp) (by simp) ?_ z
  intro w h
  cases e : w.k with
  | zero =>
    have eq : w = clearAK w := by cases w; simp_all only [clearAK]
    rw [← eq]
    exact (zero_k w (p:=241) rfl (by decide) e).proc (procRet (b:=false) rfl _)
  | succ k =>
    exact (dec_k w (p:=241) rfl (by decide) (by omega)).proc (unequal _)

theorem cmp (z : RAM) : Proc 250 z (decide (z.a > z.k)) (clearAK z) := by
  refine testPair (p:=250) rfl (by decide) rfl rfl rfl rfl (fun a k => decide (a > k))
    (by simp) (by simp) ?_ z
  intro w h
  have r := clearK (p:=255) rfl (by decide) rfl rfl w
  have e : {w with k:=0} = clearAK w := by unfold clearAK; rw [←h]
  rw [e] at r
  simp only [Nat.not_lt_zero,decide_false]
  exact r.proc (procRet rfl _)

theorem mismatch (z : RAM) : Proc 233 z (decide (z.a = z.k)) (clearAK z) := by
  have r := matchPair z
  by_cases h : z.a = z.k
  · simp only [h,ne_eq,not_true_eq_false,decide_false,decide_true] at r ⊢
    exact (r.normal (p:=233) rfl (by decide) (by decide)).proc (procRet rfl _)
  · rw [decide_eq_false h]
    rw [decide_eq_true h] at r
    exact (r.skip (p:=233) rfl (by decide) (by decide)).proc (procRet rfl _)

end Ops
#print axioms Ops.matchPair
#print axioms Ops.mismatch
#print axioms Ops.cmp

end TreeTape
