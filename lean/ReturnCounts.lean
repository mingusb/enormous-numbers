import ReturnBase

namespace ReturnLaw

variable {α β : Type}

theorem hitsCongr {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : hits xs p = hits xs q :=
  congrArg List.length (List.filter_congr h)

theorem hitsOfIff {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = true ↔ q x = true) : hits xs p = hits xs q :=
  hitsCongr fun x hx => Bool.eq_iff_iff.mpr (h x hx)

theorem hitsAll {xs : List α} {q : α → Bool} (h : ∀ x ∈ xs, q x = true) :
    hits xs q = xs.length :=
  congrArg List.length (List.filter_eq_self.mpr h)

theorem hitsNone {xs : List α} {q : α → Bool} (h : ∀ x ∈ xs, ¬q x = true) :
    hits xs q = 0 := by
  rw [hits, List.filter_eq_nil_iff.mpr h]; rfl

theorem hitsMap (xs : List β) (f : β → α) (p : α → Bool) :
    hits (xs.map f) p = hits xs (p ∘ f) := by
  simp only [hits, List.filter_map, List.length_map]

theorem hitsAppend (xs ys : List α) (p : α → Bool) :
    hits (xs ++ ys) p = hits xs p + hits ys p := by
  simp only [hits, List.filter_append, List.length_append]

theorem hitsSplit (xs : List α) (p q : α → Bool) :
    hits xs (fun x => p x && q x) + hits xs (fun x => p x && !q x) = hits xs p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold hits at *
    cases hx : p x <;> cases hy : q x <;>
      simp only [List.filter_cons, hx, hy, Bool.not_false, Bool.not_true,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem grid (xs : List α) (f : α → List β) (q : β → Bool)
    (p : α → Bool) (m : Nat)
    (h : ∀ x ∈ xs, hits (f x) q = if p x then m else 0) :
    hits (xs.flatMap f) q = hits xs p * m := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    rw [List.flatMap_cons, hitsAppend, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    cases hx : p x <;> simp [hits, hx, Nat.succ_mul, Nat.add_comm]

theorem gridLength (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ xs, (f x).length = m) : (xs.flatMap f).length = xs.length * m := by
  have allEq (ys : List β) : hits ys (fun _ => true) = ys.length := hitsAll fun _ _ => rfl
  have allXs : hits xs (fun _ => true) = xs.length := hitsAll fun _ _ => rfl
  simpa only [allEq, allXs] using grid xs f (fun _ => true) (fun _ => true) m
    (fun x hx => (allEq (f x)).trans (h x hx))

theorem wordsLength (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem tapeLength {n : Nat} {w : Tape} (hw : w ∈ words n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [words] at hw; simp [hw]
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;> simp [ih hv]

theorem block (m n : Nat) (P p q : Tape → Bool)
    (h : ∀ x y : Tape, x.length = m → y.length = n → P (x ++ y) = (p x && q y)) :
    hits (words (m+n)) P = hits (words m) p * hits (words n) q := by
  induction m generalizing P p with
  | zero =>
    rw [Nat.zero_add, hitsCongr (p := P) (q := fun y => p [] && q y)
      (fun y hy => h [] y rfl (tapeLength hy))]
    cases hx : p [] with
    | false =>
      rw [hitsNone (by simp), hitsNone (xs := words 0) (q := p) (by simp [words, hx]), Nat.zero_mul]
    | true =>
      rw [hitsAll (xs := words 0) (q := p) (by simp [words, hx]), wordsLength, Nat.pow_zero, Nat.one_mul]
      exact hitsCongr fun _ _ => rfl
  | succ m ih =>
    rw [Nat.succ_add, words, words, hitsAppend, hitsAppend,
      hitsMap, hitsMap, hitsMap, hitsMap, Nat.add_mul]
    congr 1
    · exact ih _ _ (fun x y hx hy => h (false :: x) y (by simp [hx]) hy)
    · exact ih _ _ (fun x y hx hy => h (true :: x) y (by simp [hx]) hy)

end ReturnLaw
