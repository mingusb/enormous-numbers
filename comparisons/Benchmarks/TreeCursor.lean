import TreeAccess
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000


theorem skipCells (P : Word) (n : Nat) (r : Bits) :
    Goes (onR .skipCell P (ones (n+1) ◃ r)) (onR .skipCell (P ++ ones (n+1)) r) := by
  induction n generalizing P with
  | zero => exact readR (q:=.skipCell) (x:=true) (p:=.skipCell) (y:=true) rfl P r
  | succ n ih =>
    rw [ones_s (n+1),put]
    apply (readR (q:=.skipCell) (x:=true) (p:=.skipCell) (y:=true) rfl P _).trans
    simpa only [List.append_assoc,List.singleton_append] using ih (P++[true])

theorem shiftCell {P : Word} (h : Clean P) (n : Nat) (x : Bool) (r : Bits) :
    Goes (onR (.cursor .right true) P (false ∷ (row n ◃ x ∷ r)))
      (entry ((P ++ row n ++ [false]) ◃ true ∷ r)) := by
  apply (readR (q:=.cursor .right true) (p:=.skipCell) (x:=false) (y:=true) rfl P _).trans
  rw [row,cat]
  apply (skipCells _ (n:=n) _).trans
  have pre : P ++ [true] ++ ones (n+1) = (P ++ ones (n+1)) ++ [true] := by
    rw [List.append_assoc,List.singleton_append,← ones_s,List.append_assoc,← one_end]
  rw [pre,onR,List.reverse_append]
  let w := (P ++ ones (n+1)).reverse
  apply (goL (q:=.skipCell) (p:=.last) (x:=false) (y:=false) rfl (true::w) (x ∷ r)).trans
  apply (walkR (q:=.last) (p:=.checkMore) (x:=true) (y:=false) rfl w (false ∷ x ∷ r)).trans
  apply (goR (q:=.checkMore) (p:=.extend) (x:=false) (y:=false) rfl (false::w) (x ∷ r)).trans
  have cl := h.block n []
  rw [rows,List.append_nil,row,← List.append_assoc] at cl
  have t := restore (q:=.extend) (x:=x) (y:=true) (by cases x <;> rfl) cl r
  rw [onR,List.reverse_append,List.reverse_append] at t
  rw [← List.append_assoc P]
  exact t

theorem moveRight {p : Nat} (h : opAt p = .data .right) (ok : p+1 < 333)
    (l : List Nat) (k : Nat) (ks : List Nat) (n : Nat) (x : Bool) (r : Bits) :
    Goes (pos p l (rows (k::ks) ◃ false ∷ (row n ◃ x ∷ r)))
       (pos (p+1) l (rows (k::ks) ◃ row n ◃ false ∷ true ∷ r)) := by
  apply (cursor rfl h l k ks _).trans
  apply (shiftCell ((cleanAddr _ _).rows' _) _ _ _).trans
  rw [List.append_assoc,List.append_assoc,afterData,cat,cat]
  exact scanStart _ ok _

theorem reverseCells (w : Word) (n : Nat) (r : Bits) :
    Goes (split .prevScan ((w ++ ones n).reverse) r)
      (onR .prevFirst w (ones n ◃ r)) ∨
    w.reverse.head? ≠ some false := by
  by_cases e : w.reverse.head? = some false
  · left
    induction n generalizing r with
    | zero =>
      rw [show ones 0 = [] by rfl,List.append_nil,onR]
      cases z : w.reverse with
      | nil => simp [z] at e
      | cons x t =>
        have ex : x = false := by simpa only [z,List.head?_cons,Option.some.injEq] using e
        subst x
        exact walkR (q:=.prevScan) (p:=.prevFirst) (x:=false) (y:=false) rfl t r
    | succ n ih =>
      rw [one_end,← List.append_assoc,List.reverse_append,cat]
      exact (walkL (q:=.prevScan) (p:=.prevScan) (x:=true) (y:=true) rfl
        (w ++ ones n).reverse r).trans (ih (true ∷ r))
  · exact Or.inr e

theorem unshiftCell {P : Word} (h : Clean P) (e : P.reverse.head? = some false)
    (n : Nat) (r : Bits) :
    Goes (onR (.cursor .left true) (P ++ row n) (false ∷ r))
      (entry (P ◃ false ∷ (row n ◃ r))) := by
  rw [onR,row,← List.append_assoc,List.reverse_append]
  apply (goL (q:=.cursor .left true) (p:=.prevGap) (x:=false) (y:=false)
    rfl (false::(P ++ ones (n+1)).reverse) r).trans
  apply (walkL (q:=.prevGap) (p:=.prevScan) (x:=false) (y:=true)
    rfl (P ++ ones (n+1)).reverse (false ∷ r)).trans
  apply ((reverseCells P (n+1) (true ∷ false ∷ r)).resolve_right (fun k => k e)).trans
  have l : ones (n+1) ◃ true ∷ false ∷ r = true ∷ (ones (n+1) ◃ false ∷ r) := by
    have a := cat (ones (n+1)) [true] (false ∷ r)
    rw [← one_end,ones_s (n+1)] at a
    exact a.symm
  rw [l,cat]
  exact restore (q:=.prevFirst) (x:=true) (y:=false) rfl h _

theorem ends (P : Word) (k : Nat) (ks : List Nat) :
    (P ++ rows (k::ks)).reverse.head? = some false := by
  induction ks generalizing P k with
  | nil =>
    simp only [rows,List.append_nil,row,← List.append_assoc,List.reverse_append]; rfl
  | cons m ks ih =>
    rw [rows,← List.append_assoc]
    exact ih _ _

theorem moveLeft {p : Nat} (h : opAt p = .data .left) (ok : p+1 < 333)
    (l : List Nat) (k : Nat) (ks : List Nat) (n : Nat) (r : Bits) :
    Goes (pos p l (rows (k::ks) ◃ row n ◃ false ∷ r))
       (pos (p+1) l (rows (k::ks) ◃ false ∷ (row n ◃ r))) := by
  have t := cursor rfl h l k (ks ++ [n]) r
  rw [← List.cons_append,rows_add,show rows [n] = row n by simp [rows],cat,← List.append_assoc] at t
  apply t.trans
  apply (unshiftCell ((cleanAddr _ _).rows' _) (ends _ _ _) n r).trans
  rw [afterData]
  exact scanStart _ ok _
#print axioms moveLeft
#print axioms moveRight

end TreeTape
