import DovetailLiteralJobs

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

open Fusion.Dot

def reuse (t w : Message) := bySpace (fun A =>
  realize A A fun x =>
    evalAt A A (evalAt A (A → A) w x) x) t

theorem realizePoint {A B : Index} (f : A → B) (k : Message → Message)
    (h : ∀ a, k (point a) = point (f a)) : realize A B k = point f := by
  have p : ∃ g : A → B, ∀ a, point (g a) = k (point a) :=
    ⟨f,fun a => (h a).symm⟩
  unfold realize graph
  rw [dite_eq_left p]
  apply congrArg (@point (A → B))
  funext a
  have e : point (choose p a) = point (f a) := (choose_spec p a).trans (h a)
  exact (show ∀ x y : B, point x = point y → x = y from by intro x y u;cases u;rfl) _ _ e

theorem reuseEq (A : Index) (f : A → A → A) :
    reuse (space A) (point f) = point (fun x => f x x) := by
  rw [reuse,bySpace]
  apply realizePoint
  intro a
  simp only [evalAt,opened]

theorem hasReuse : Knows.{9} (reuse) 43 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasRealize.any s3
  have u2 := variableHere s2 Index
  have u3 := app99 u1 u2
  have u4 := app99 u3 u2
  let s4 := extend s3 Message
  have u5 := hasApplyTm.any s4
  have u6 := u2.pull Message
  have u7 := app99 u5 u6
  have u8 := app99 u7 u6
  have u9 := hasArrow.any s4
  have u10 := app99 u9 u6
  have u11 := app99 u10 u6
  have u12 := app99 u7 u11
  have u13 := variableHere s1 Message
  have u14 := u13.pull Index
  have u15 := u14.pull Message
  have u16 := app99 u12 u15
  have u17 := variableHere s3 Message
  have u18 := app99 u16 u17
  have u19 := app99 u8 u18
  have u20 := app99 u19 u17
  have u21 := lam99 u20
  have u22 := app99 u4 u21
  have u23 := lam99 u22
  have u24 := app99 u0 u23
  have u25 := variableHere home Message
  have u26 := u25.pull Message
  have u27 := app99 u24 u26
  have u28 := lam99 u27
  have u29 := lam99 u28
  exact u29

theorem canReuse {A : Index} {f : A → A → A} (h : Knows.{9} (space A) 1)
    (q : Knows.{9} (point f) 1) : Knows.{9} (point (fun x => f x x)) 47 := by
  rw [← reuseEq]
  exact app99 (app99 hasReuse h) q

end
end Dovetail.Code
