import DovetailFair

namespace Dovetail

theorem bitOfPack {bs : List Bool} {i : Nat} {b : Bool} (v : bs[i]? = some b) :
    (pack bs).testBit i = b := by
  induction bs generalizing i with
  | nil => simp at v
  | cons a t ih =>
    cases i with
    | zero =>
      have e : a = b := Option.some.inj v
      rw [pack,Nat.testBit_zero,e]
      cases b <;> simp [Nat.add_mod]
    | succ i =>
      rw [pack,Nat.testBit_succ,show (2 * pack t + a.toNat)/2 = pack t by
        have h := a.toNat_le
        omega]
      exact ih v

theorem packBound (bs : List Bool) : pack bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons a l ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    have h := a.toNat_le
    omega

theorem bitAt {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    (output r).testBit (address p) = (run p (r-p.cost)).isNone := by
  cases r with
  | zero => omega
  | succ r =>
    have u : address p < (flags (r+1)).length := by
      rw [observations,List.length_map]
      exact seat h c
    apply bitOfPack
    rw [trace,List.getElem?_append_left u]
    exact observed h c

theorem history {j r : Nat} (e : j ≤ r) :
    ∃ tail, trace r = tail ++ trace j := by
  induction e with
  | refl => exact ⟨[],rfl⟩
  | @step i _ ih =>
    obtain ⟨l,w⟩ := ih
    exact ⟨flags (i+1) ++ l,by rw [trace,w,List.append_assoc]⟩

/-- One integer records every intermediate observation, including
those made before a later halt. -/
theorem previousBit {p : Job} (h : p.valid) {j r} (c : p.cost < j) (e : j ≤ r) :
    (output r).testBit ((trace r).length - (trace j).length + address p) =
      (run p (j-p.cost)).isNone := by
  obtain ⟨l,w⟩ := history e
  apply bitOfPack
  rw [w,List.length_append,Nat.add_sub_cancel,List.getElem?_append_right
    (Nat.le_add_right l.length _),Nat.add_sub_cancel_left]
  cases j with
  | zero => omega
  | succ j =>
    have u : address p < (flags (j+1)).length := by
      rw [observations,List.length_map]
      exact seat h c
    rw [trace,List.getElem?_append_left u]
    exact observed h c

theorem highBit (t : Nat) :
    ∃ l, trace (t+1) = l ++ [true] := by
  induction t with
  | zero => exact ⟨[],rfl⟩
  | succ t ih =>
    obtain ⟨l,w⟩ := ih
    exact ⟨flags (t+2) ++ l,by rw [trace,w,List.append_assoc]⟩

theorem bitLength (t : Nat) :
    2^((trace (t+1)).length-1) ≤ output (t+1) ∧
    output (t+1) < 2^(trace (t+1)).length := by
  refine ⟨?_,packBound _⟩
  apply Nat.le_of_not_gt
  intro h
  have z := Nat.testBit_lt_two_pow h
  have b : (output (t+1)).testBit ((trace (t+1)).length-1) = true := by
    apply bitOfPack
    obtain ⟨l,w⟩ := highBit t
    rw [w,List.length_append,List.length_singleton,Nat.add_sub_cancel,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  exact Bool.noConfusion (z.symm.trans b)

end Dovetail
