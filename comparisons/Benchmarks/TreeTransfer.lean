import TreeCopy
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000


def closedFile (a : Nat) (ks : List Nat) (n : Nat) (r : Bits) :=
  rows (a::0::ks) ◃ true ∷ (row n ◃ r)

theorem addReg {q : Nat} (ok : q < 333) (l ks : List Nat) (a n : Nat) (r : Bits) :
    Goes (pos 327 (q::l) (work a 0 ks n r)) (pos q l (closedFile (a+n) ks n r)) := by
  apply (call (p:=327) (q:=259) rfl (by decide) _ _).trans
  apply (addAt _ _ _ (by decide) _ _).trans
  apply (unmark (p:=328) _ _ _ _ rfl (by decide)).trans
  exact ret (p:=329) (b:=false) rfl ok _ _

theorem putReg {q : Nat} (ok : q < 333) (l ks : List Nat) (a n : Nat) (r : Bits) :
    Goes (pos 330 (q::l) (work a 0 ks n r)) (pos q l (closedFile 0 ks a r)) := by
  apply (call (p:=330) (q:=299) rfl (by decide) _ _).trans
  apply (putAt _ _ _ (by decide) _ _).trans
  apply (unmark (p:=331) _ _ _ _ rfl (by decide)).trans
  exact ret (p:=332) (b:=false) rfl ok _ _

variable {p q : Nat} (ks : List Nat)
theorem loadReg (h : opAt p = .data (.mark (ks.length+2)))
    (ok : p+1 < 333) (j : opAt (p+1) = .jump 327)
    (t : q < 333) (l : List Nat) (a n : Nat) (r : Bits) :
    Goes (pos p (q::l) (closedFile a ks n r)) (pos q l (closedFile (a+n) ks n r)) := by
  apply (mark _ _ _ _ _ h ok).trans
  apply (jump j (by decide) _ _).trans
  exact addReg t _ _ _ _ _

theorem writeReg (h : opAt p = .data (.mark (ks.length+2)))
    (ok : p+1 < 333) (j : opAt (p+1) = .jump 330)
    (t : q < 333) (l : List Nat) (a n : Nat) (r : Bits) :
    Goes (pos p (q::l) (closedFile a ks n r)) (pos q l (closedFile 0 ks a r)) := by
  apply (mark _ _ _ _ _ h ok).trans
  apply (jump j (by decide) _ _).trans
  exact putReg t _ _ _ _ _

theorem writeShort (h : opAt p = .data (.mark (ks.length+2)))
    (ok : p+2 < 333) (j : opAt (p+1) = .call 330)
    (l : List Nat) (a n : Nat) (r : Bits) :
    Goes (pos p l (closedFile a ks n r)) (pos (p+2) l (closedFile 0 ks a r)) := by
  apply (mark _ _ _ _ _ h (by omega)).trans
  apply (call j (by decide) _ _).trans
  exact putReg ok _ _ _ _ _

theorem closed_add (h : opAt p = .data (.reg true (ks.length+2))) (ok : p+1 < 333)
    (l : List Nat) (a n : Nat) (r : Bits) :
    Goes (pos p l (closedFile a ks n r)) (pos (p+1) l (closedFile a ks (n+1) r)) := by
  have g := (guarded a 0 ks).add h ok l n r
  rw [cat,cat] at g
  exact g

theorem closed_sub (h : opAt p = .data (.reg false (ks.length+2))) (ok : p+2 < 333)
    (l : List Nat) (a n : Nat) (r : Bits) :
    Goes (pos p l (closedFile a ks (n+1) r)) (pos (p+2) l (closedFile a ks n r)) := by
  have g := (guarded a 0 ks).sub h ok l n r
  rw [cat,cat] at g
  exact g

theorem closed_zero (h : opAt p = .data (.reg false (ks.length+2))) (ok : p+1 < 333)
    (l : List Nat) (a : Nat) (r : Bits) :
    Goes (pos p l (closedFile a ks 0 r)) (pos (p+1) l (closedFile a ks 0 r)) := by
  have g := (guarded a 0 ks).zero h ok l r
  rw [cat] at g
  exact g
#print axioms loadReg
#print axioms writeReg
#print axioms writeShort

end TreeTape
