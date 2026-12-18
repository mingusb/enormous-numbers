import ColorCoagulation

namespace Fusion
open Classical
noncomputable section

variable {u v : Rate} {d : Medium} {n k i j : Nat} {f g : Particle}

theorem stays (a : f ∈ cloud d u v i) (h : i ≤ j) : f ∈ cloud d u v j := by
  induction h with
  | refl => exact a
  | step _ e => exact List.mem_append_left _ e

theorem collides {r : Reaction} (p : r ∈ d) (x : f ∈ cloud d u v i)
    (y : g ∈ cloud d u v j) : r f g ∈ cloud d u v (max i j+1) := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,stays x (Nat.le_max_left i j),?_⟩)
  exact List.mem_flatMap.mpr ⟨_,stays y (Nat.le_max_right i j),List.mem_map_of_mem p⟩

theorem atom_inj {A : Type 8} {a b : A} (e : Dot.point a = Dot.point b) : a = b := by
  cases e
  rfl

theorem rate_inj {f g : Rate} (h : fixed f = fixed g) : f = g := by
  funext i
  exact congrArg ULift.down (congrFun (atom_inj h) (ULift.up i))

theorem emits {a : Particle} (e : fixed f₁ = a []) (x : Nat) :
    amount a x = f₁ x := by
  have q : ∃ f, fixed f = a [] := ⟨f₁,e⟩
  rw [amount,dite_eq_left q,rate_inj ((choose_spec q).trans e.symm)]

theorem in_sum {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | p
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih p) (Nat.le_add_left _ _)

theorem component (h : f ∈ cloud d u v i) (b : i ≤ n) {z : Rate}
    (e : fixed z = f []) : 2 ^ (n+z n) < joint d u v n := by
  have t : z n ≤ yieldAt (cloud d u v n) n := by
    rw [← emits e n]
    exact in_sum (List.mem_map_of_mem (f:=fun p => amount p n) (stays h b))
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

theorem splitAt (d : Medium) (i j n) :
    joint d (population d i) (population d j) n ≤ population d (i+j+1) n := by
  rw [population]
  unfold collect
  refine in_sum (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩)
  simp only [dite_eq_left (show i ≤ i+j by omega),Nat.add_sub_cancel_left]

theorem alwaysLeft (d : Medium) (u v : Rate) (n) : 2 ^ (n+u n) < joint d u v n :=
  component (i:=0) (f:=one (fixed u)) List.mem_cons_self (Nat.zero_le _) rfl

theorem alwaysRight (d : Medium) (u v : Rate) (n) : 2 ^ (n+v n) < joint d u v n :=
  component (i:=0) (f:=one (fixed v)) (List.mem_cons_of_mem _ List.mem_cons_self)
    (Nat.zero_le _) rfl

theorem next (d : Medium) (i n) :
    2^(n+population d i n) < population d (i+1) n :=
  Nat.lt_of_lt_of_le (alwaysLeft _ _ _ _) (splitAt d i 0 n)

theorem step (d : Medium) (i n) : population d i n < population d (i+1) n :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self) (next d i n)

theorem older (a : i ≤ j) (n : Nat) : population d i n ≤ population d j n := by
  induction a with
  | refl => exact Nat.le_refl _
  | @step k _ t => exact Nat.le_trans t (Nat.le_of_lt (step _ _ _))

theorem starting (d : Medium) (i n) : n < population d i n := by
  have e : n < population d 0 n := by rw [population]; exact Nat.lt_succ_self _
  exact Nat.lt_of_lt_of_le e (older (Nat.zero_le _) _)

theorem initialRoom : 2^256 ≤ patterns medium := by
  have a : 16 ≤ medium.length := by
    unfold medium recipes
    rw [List.cons_append,List.flatten_cons,List.length_append]
    exact Nat.le_add_right basic.length _
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul a a)

end
end Fusion
