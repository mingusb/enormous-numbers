import ColorMix

namespace TreeColors
noncomputable section
namespace Mix
open Vanish

def Within (b : Nat) (v : Mass) := Each (fun a : Int => a.natAbs ≤ b) v
def sub (v w : Mass) : Mass :=
  (v.1-w.1,v.2.1-w.2.1,v.2.2.1-w.2.2.1,v.2.2.2-w.2.2.2)

theorem diff (K : Kernel) (v w : Mass) : step K (sub v w) = sub (step K v) (step K w) := by
  simp only [sub,step,dot,Prod.mk.injEq]
  grind

theorem closeRow {a v r b} (u : Each (near r) a) (h : total v = 0) (s : Within b v) :
    (a.1*v.1 + dot a.2 v.2).natAbs ≤ 4*r*b := by
  let f := fun x y : Int => (x-4*(r : Int))*y
  have p {x y} (l : near r x) (m : Int.natAbs y ≤ b) : (f x y).natAbs ≤ r*b := by
    unfold f;rw [Int.natAbs_mul]
    exact Nat.mul_le_mul l m
  have e : a.1*v.1 + dot a.2 v.2 =
      f a.1 v.1 + f a.2.1 v.2.1 + f a.2.2.1 v.2.2.1 + f a.2.2.2 v.2.2.2 := by
    unfold total at h
    unfold f dot
    grind
  rw [e]
  have t := p u.1 s.1
  have q := p u.2.1 s.2.1
  have m := p u.2.2.1 s.2.2.1
  have d := p u.2.2.2 s.2.2.2
  have z := Int.natAbs_add_le (f a.1 v.1) (f a.2.1 v.2.1)
  have w := Int.natAbs_add_le (f a.1 v.1 + f a.2.1 v.2.1) (f a.2.2.1 v.2.2.1)
  have j := Int.natAbs_add_le (f a.1 v.1 + f a.2.1 v.2.1 + f a.2.2.1 v.2.2.1)
    (f a.2.2.2 v.2.2.2)
  rw [Nat.mul_assoc]
  omega

theorem closeStep {r K b v} (a : Fair r K) (h : total v = 0) (s : Within b v) :
    total (step K v) = 0 ∧ Within (4*r*b) (step K v) := by
  refine ⟨by rw [a.2.2,h,Int.mul_zero],?_⟩
  exact ⟨closeRow a.1.1 h s,closeRow a.1.2.1 h s,closeRow a.1.2.2.1 h s,
    closeRow a.1.2.2.2 h s⟩

/-- Divide by (16r)^k to get a factor 1/4^k, for every schedule. -/
theorem contract {r : Nat} {ks : List Kernel} {v w b}
    (a : ∀ K ∈ ks, Fair r K) (h : total v = total w) (s : Within b (sub v w)) :
    Within ((4*r)^ks.length*b) (sub (evolve ks v) (evolve ks w)) := by
  have t : total (sub v w) = 0 := by unfold total at h ⊢;simp only [sub]; omega
  suffices total (sub (evolve ks v) (evolve ks w)) = 0 ∧
      Within ((4*r)^ks.length*b) (sub (evolve ks v) (evolve ks w)) from this.2
  induction ks with
  | nil => rw [List.length_nil,Nat.pow_zero,Nat.one_mul];exact ⟨t,s⟩
  | cons K ks ih =>
    obtain ⟨q,m⟩ := List.forall_mem_cons.mp a
    obtain ⟨c,d⟩ := ih m
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    have e := closeStep q c d
    rw [diff] at e
    exact e

end Mix

end
end TreeColors
