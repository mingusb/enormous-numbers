import DovetailLists

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem hasTUnit : Knows.{9} (ULift.{8} Unit) 1 :=
  castKey (List.mem_of_getElem? (i:=0) rfl)

theorem hasTEmpty : Knows.{9} (ULift.{8} Empty) 1 :=
  castKey (List.mem_of_getElem? (i:=1) rfl)

theorem hasTNat : Knows.{9} (ULift.{8} Nat) 1 :=
  castKey (List.mem_of_getElem? (i:=2) rfl)

theorem hasTProp : Knows.{9} (ULift.{8} Prop) 1 :=
  castKey (List.mem_of_getElem? (i:=3) rfl)

theorem hasTBool : Knows.{9} (ULift.{8} Bool) 1 :=
  castKey (List.mem_of_getElem? (i:=4) rfl)

theorem hasTInt : Knows.{9} (ULift.{8} Int) 1 :=
  castKey (List.mem_of_getElem? (i:=5) rfl)

theorem hasCountFn : Knows.{9} (fun f : Nat → Nat => Fusion.Dot.point (fun n : Count => ULift.up.{8} (f n.down))) 20 := by
  let s1 := extend home (Nat → Nat)
  have u0 := hasRealize.any s1
  have u1 := hasTNat.any s1
  have u2 := app99 u0 u1
  have u3 := app99 u2 u1
  let s2 := extend s1 Message
  have u4 := hasReadN.any s2
  have u5 := variableHere s1 Message
  have u6 := app99 u4 u5
  let s3 := extend s2 Nat
  have u7 := hasNumber.any s3
  have u8 := variableHere home (Nat → Nat)
  have u9 := u8.pull Message
  have u10 := u9.pull Nat
  have u11 := variableHere s2 Nat
  have u12 := app00 u10 u11
  have u13 := app09 u7 u12
  have u14 := lam09 u13
  have u15 := app99 u6 u14
  have u16 := lam99 u15
  have u17 := app99 u3 u16
  have u18 := lam09 u17
  refine Has.same u18 ?_
  intro i
  funext f
  dsimp only [realize,graph]
  let g := fun n : Count => ULift.up.{8} (f n.down)
  have e : ∃ k : Count → Count, ∀ j, Fusion.Dot.point (k j) = countCase (.point j) (fun x => putCount (f x)) := by
    exact ⟨g,by intro j; simp [countCase,accept];rfl⟩
  rw [dite_eq_left e]
  congr 1
  funext j
  have h := choose_spec e j
  simp [countCase,accept] at h
  exact (show ∀ a b : Count, Fusion.Dot.point a = Fusion.Dot.point b → a = b from by intro a b u; cases u; rfl) _ _ h

end
end Dovetail.Code
