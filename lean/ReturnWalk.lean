import ReturnExample

namespace ReturnLaw

theorem coverTape {n : Nat} {w : Tape} : w ∈ words n ↔ w.length = n := by
  refine ⟨tapeLength,?_⟩
  intro e
  subst n
  induction w with
  | nil => simp [words]
  | cons b w ih =>
    rw [List.length_cons, words]
    cases b with
    | false => exact List.mem_append_left _ (List.mem_map_of_mem ih)
    | true => exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem prependNodup (b : Bool) {xs : List Tape} (h : xs.Nodup) :
    (xs.map (b :: ·)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih nd⟩
    intro bad
    obtain ⟨t,ht,he⟩ := List.mem_map.mp bad
    exact no ((List.cons.inj he).2 ▸ ht)

theorem uniqueTape (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨prependNodup false ih, prependNodup true ih, ?_⟩
    intro a ha b hb e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact Bool.noConfusion (List.cons.inj e).1

/-- Signed displacement from the starting point. -/
def position : Tape → Int
  | [] => 0
  | true :: w => position w + 1
  | false :: w => position w - 1

theorem displacement (w : Tape) : position w = 2 * (heads w : Int) - (w.length : Int) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [position, heads] <;> omega

theorem noOdd {w : Tape} {i : Nat} (h : 2*i+1 ≤ w.length) :
    position (w.take (2*i+1)) ≠ 0 := by
  rw [displacement, List.length_take, Nat.min_eq_left h]
  omega

theorem recordsWalk {n i : Nat} {w : Tape} (h : w ∈ words (2*n)) (hi : i < n) :
    (report n w)[i]? = some true ↔ position (w.take (2*(i+1))) = 0 := by
  rw [getReport hi, Option.some.injEq, home, decide_eq_true_eq,
    displacement, List.length_take, Nat.min_eq_left (by have := tapeLength h; omega)]
  omega

theorem atEnd {n : Nat} {w : Tape} (h : w ∈ words (2*n)) :
    lastHome (report n w) = true ↔ position w = 0 := by
  rw [lastReturn n w (tapeLength h), decide_eq_true_eq, displacement, tapeLength h]
  omega

end ReturnLaw
