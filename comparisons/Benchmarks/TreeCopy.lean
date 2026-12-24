import TreeCursor
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000


def work (a t : Nat) (ks : List Nat) (n : Nat) (r : Bits) :=
  rows (a::t::ks) ◃ false ∷ (row n ◃ r)
theorem workA (a t : Nat) (ks : List Nat) (n : Nat) (r : Bits) :
    work a t ks n r = row a ◃ rows (t::ks) ◃ false ∷ (row n ◃ r) := by
  rw [work,rows,cat]
theorem workT (a t : Nat) (ks : List Nat) (n : Nat) (r : Bits) :
    work a t ks n r = row a ◃ row t ◃ rows ks ◃ false ∷ (row n ◃ r) := by
  rw [workA,rows,cat]
theorem workN (a t : Nat) (ks : List Nat) (n : Nat) (r : Bits) :
    work a t ks n r = (rows (a::t::ks) ++ [false]) ◃ row n ◃ r := by
  rw [cat]; rfl

theorem jump {p q : Nat} (e : opAt p = .jump q) (ok : q < 333) (l : List Nat) (s : Bits) :
    Goes (pos p l s) (pos q l s) := goJump e ok _
theorem call {p q : Nat} (e : opAt p = .call q) (ok : q < 333) (l : List Nat) (s : Bits) :
    Goes (pos p l s) (pos q ((p+1)::l) s) := by
  rw [pos,pos,rows,cat]; exact goCall e ok _
theorem ret {p q : Nat} {b : Bool} (e : opAt p = .ret b) (ok : q+b.toNat < 333)
    (l : List Nat) (s : Bits) : Goes (pos p (q::l) s) (pos (q+b.toNat) l s) := by
  rw [pos,pos,rows,cat]; exact goRet e ok _

variable (l ks : List Nat) (r : Bits)
theorem copyOne (a n t : Nat) :
    Goes (pos 259 l (work a t ks n r)) (pos 264 l (work (a+n) (t+n) ks 0 r)) := by
  induction n generalizing a t with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,workN]
    exact ((selected _ _).zero (p:=259) rfl (by decide) l r).trans
      (jump (q:=264) rfl (by decide) l _)
  | succ n ih =>
    have g : Goes (pos 259 l (work a t ks (n+1) r)) (pos 261 l (work a t ks n r)) := by
      rw [workN,workN]; exact (selected _ _).sub rfl (by decide) _ _ _
    have h : Goes (pos 261 l (work a t ks n r)) (pos 262 l (work (a+1) t ks n r)) := by
      rw [workA,workA]; exact accum.add rfl (by decide) _ _ _
    have j : Goes (pos 262 l (work (a+1) t ks n r)) (pos 263 l (work (a+1) (t+1) ks n r)) := by
      rw [workT,workT]; exact (temp _).add rfl (by decide) _ _ _
    rw [show a+(n+1)=a+1+n by omega,show t+(n+1)=t+1+n by omega]
    exact g.trans (h.trans (j.trans ((jump (q:=259) rfl (by decide) l _).trans (ih _ _))))

theorem copyTwo (a n t : Nat) :
    Goes (pos 264 l (work a t ks n r)) (pos 268 l (work a 0 ks (n+t) r)) := by
  induction t generalizing n with
  | zero =>
    rw [Nat.add_zero,workT]
    exact ((temp _).zero (p:=264) rfl (by decide) l _).trans
      (jump (q:=268) rfl (by decide) l _)
  | succ t ih =>
    have g : Goes (pos 264 l (work a (t+1) ks n r)) (pos 266 l (work a t ks n r)) := by
      rw [workT,workT]; exact (temp _).sub rfl (by decide) _ _ _
    have h : Goes (pos 266 l (work a t ks n r)) (pos 267 l (work a t ks (n+1) r)) := by
      rw [workN,workN]; exact (selected _ _).add rfl (by decide) _ _ _
    rw [show n+(t+1)=n+1+t by omega]
    exact g.trans (h.trans ((jump (q:=264) rfl (by decide) l _).trans (ih _)))

theorem clearAt {p : Nat} (d : opAt p = .data (.here false))
    (e : opAt (p+1) = .jump (p+3)) (f : opAt (p+2) = .jump p) (ok : p+3 < 333)
    (a n : Nat) :
    Goes (pos p l (work a 0 ks n r)) (pos (p+3) l (work a 0 ks 0 r)) := by
  rw [workN,workN]
  induction n with
  | zero =>
    exact ((selected _ _).zero d (by omega) l r).trans (jump e ok l _)
  | succ n ih =>
    exact ((selected _ _).sub d (by omega) l _ r).trans ((jump f (by omega) l _).trans ih)

theorem storeAt (a n : Nat) :
    Goes (pos 302 l (work a 0 ks n r)) (pos 306 l (work 0 0 ks (n+a) r)) := by
  induction a generalizing n with
  | zero =>
    rw [Nat.add_zero,workA]
    exact (accum.zero (p:=302) rfl (by decide) l _).trans
      (jump (q:=306) rfl (by decide) l _)
  | succ a ih =>
    have g : Goes (pos 302 l (work (a+1) 0 ks n r)) (pos 304 l (work a 0 ks n r)) := by
      rw [workA,workA]; exact accum.sub rfl (by decide) _ _ _
    have h : Goes (pos 304 l (work a 0 ks n r)) (pos 305 l (work a 0 ks (n+1) r)) := by
      rw [workN,workN]; exact (selected _ _).add rfl (by decide) _ _ _
    rw [show n+(a+1)=n+1+a by omega]
    exact g.trans (h.trans ((jump (q:=302) rfl (by decide) l _).trans (ih _)))

theorem addAt {q : Nat} (ok : q < 333) (a n : Nat) :
    Goes (pos 259 (q::l) (work a 0 ks n r)) (pos q l (work (a+n) 0 ks n r)) := by
  have g := copyOne (q::l) ks r a n 0
  rw [Nat.zero_add] at g
  have h := copyTwo (q::l) ks r (a+n) 0 n
  rw [Nat.zero_add] at h
  exact g.trans (h.trans (ret (p:=268) (b:=false) rfl ok l _))

theorem putAt {q : Nat} (ok : q < 333) (a n : Nat) :
    Goes (pos 299 (q::l) (work a 0 ks n r)) (pos q l (work 0 0 ks a r)) := by
  have g := clearAt (q::l) ks r (p:=299) rfl rfl rfl (by decide) a n
  have h := storeAt (q::l) ks r a 0
  rw [Nat.zero_add] at h
  exact g.trans (h.trans (ret (p:=306) (b:=false) rfl ok l _))

#print axioms addAt
#print axioms putAt

end TreeTape
