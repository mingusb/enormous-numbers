import ColorMinimal

/-! Amplifying a play by embedding entire rounds under decreasing markers. -/
namespace TreeColors
noncomputable section

/-- The last budget after k full games. -/
def bank (f : Rate) : Nat → Rate
  | 0 => fun n => n
  | k+1 => fun n => bank f k (n + f n)

theorem bankBase (f : Rate) (k n : Nat) : n ≤ bank f k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Nat.le_add_right n (f n)) (ih _)

theorem bankMore {f : Rate} {n} (h : ∀ m, n ≤ m → 0 < f m)
    {k : Nat} (l : 0 < k) : n < bank f k n := by
  cases k with
  | zero => omega
  | succ k =>
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (h n (Nat.le_refl _))) (bankBase f k _)

theorem enrich {f : Rate} {n} (h : ∀ m, n ≤ m → 0 < f m)
    {k : Nat} (l : 2 ≤ k) : f n < bank f k n - n := by
  cases k with
  | zero => omega
  | succ k =>
    have e := bankMore (f:=f) (n:=n+f n) (fun m a => h m (by omega)) (k:=k) (by omega)
    rw [bank]
    change f n < bank f k (n+f n) - n
    omega

structure Coding {A B : Type} (R : A → A → Prop) (S : Nat → A → Prop)
    (T : B → B → Prop) (U : Nat → B → Prop) (c : Nat → A → B) (floor : Nat) : Prop where
  fits : ∀ {t j x}, floor ≤ t → 0 < j → j ≤ t → S t x → U t (c j x)
  reflect : ∀ {i j x y}, 0 < i → 0 < j → T (c i x) (c j y) → i ≤ j ∧ R x y

theorem pack {A B : Type} [Inhabited B]
    {R : A → A → Prop} {S : Nat → A → Prop}
    {T : B → B → Prop} {U : Nat → B → Prop}
    {c : Nat → A → B} {a : Nat} {f : Rate}
    (cc : Coding R S T U c a)
    (plays : ∀ n, ∃ x, Avoid R (fun i => S (n+i)) (f n) x)
    (k n : Nat) (lo : a ≤ n) (fit : k ≤ n) :
    ∃ x, Avoid T (fun i => U (n+i)) (bank f k n - n) x ∧
      ∀ i, i < bank f k n - n → ∃ j, 0 < j ∧ j ≤ k ∧ ∃ y, x i = c j y := by
  induction k generalizing n with
  | zero =>
    simp only [bank,Nat.sub_self]
    exact ⟨default,⟨fun _ _ => by omega,fun _ _ _ _ => by omega⟩,fun _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨x,b,h⟩ := plays n
    obtain ⟨y,⟨d,g⟩,e⟩ := ih (n+f n) (by omega) (by omega)
    let z := fun i => if i < f n then c (k+1) (x i) else y (i-f n)
    have left (i : Nat) (l : i < f n) : z i = c (k+1) (x i) := ite_eq_left l
    have right (i : Nat) (l : f n ≤ i) : z i = y (i-f n) := ite_eq_right (Nat.not_lt_of_le l)
    rw [bank]
    dsimp only
    refine ⟨z,⟨?_,?_⟩,?_⟩
    · intro i l
      by_cases w : i < f n
      · rw [left i w]
        exact cc.fits (by omega) (by omega) (by omega) (b i w)
      rw [right i (by omega),show n+i = n+f n+(i-f n) by omega]
      exact d _ (by omega)
    · intro i j l u
      by_cases w : j < f n
      · rw [left i (by omega),left j w]
        exact fun p => h i j l w (cc.reflect (by omega) (by omega) p).2
      rw [right j (by omega)]
      by_cases o : i < f n
      · obtain ⟨r,hr,le,t,eq⟩ := e (j-f n) (by omega)
        rw [left i o,eq]
        exact fun p => Nat.not_le_of_lt (Nat.lt_succ_of_le le) (cc.reflect (by omega) hr p).1
      rw [right i (by omega)]
      exact g _ _ (by omega) (by omega)
    intro i l
    by_cases w : i < f n
    · exact ⟨k+1,by omega,Nat.le_refl _,x i,left i w⟩
    obtain ⟨r,hr,le,t,eq⟩ := e (i-f n) (by omega)
    exact ⟨r,hr,by omega,t,(right i (by omega)).trans eq⟩

end
end TreeColors
