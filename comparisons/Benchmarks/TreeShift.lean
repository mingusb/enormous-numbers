import TreeFlow
/-! Variable-length binary tape shifts. The critical invariant is that no
internal prefix contains three consecutive zeros. The same tests locate the
left boundary after a shift, independently of any bound on the counters. -/
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev Word := List Bool
def put : Word → Bits → Bits
 | [], s => s
 | x::w, s => x ∷ put w s
infixr:64 " ◃ " => put

@[simp] theorem cat (u v : Word) (s : Bits) : (u ++ v) ◃ s = u ◃ v ◃ s := by
  induction u with
  | nil => rfl
  | cons x u h => exact congrArg (push x) h

def split (q : Q) : Word → Bits → Config
 | [], r => ⟨q,zeros,false ∷ r⟩
 | x::w, r => ⟨q,w ◃ zeros,x ∷ r⟩

def framed (q : Q) (w : Word) (r : Bits) := Config.mk q (w ◃ zeros) r
def entry (r : Bits) := Config.mk .first zeros (false ∷ r)

variable {w : Word} {k : Nat} {q p : Q} {x y z : Bool} {r : Bits}

theorem goL (h : move q x = lt p y) (w : Word) (r : Bits) :
    Goes (framed q w (x ∷ r)) (split p w (y ∷ r)) := by
  cases w with
  | nil =>
    have a : Goes ⟨q,false ∷ zeros,x ∷ r⟩ ⟨p,zeros,false ∷ y ∷ r⟩ := Goes.left h
    rw [blank] at a
    exact a
  | cons a w => exact Goes.left h

theorem goR (h : move q x = rt p y) (w : Word) (r : Bits) :
    Goes (framed q w (x ∷ r)) (framed p (y::w) r) := Goes.right h

theorem walkR (h : move q x = rt p y) (w : Word) (r : Bits) :
    Goes (split q (x::w) r) (framed p (y::w) r) := Goes.right h

theorem walkL (h : move q x = lt p y) (w : Word) (r : Bits) :
    Goes (split q (x::w) r) (split p w (y ∷ r)) := goL h w r

inductive Safe : Word → Nat → Prop
 | nil : Safe [] 0
 | bit {w : Word} {k : Nat} (a : Safe w 0) (b : k ≤ 2) : Safe (true::w) k
 | gap {w : Word} {k : Nat} (a : Safe w (k+1)) : Safe (false::w) k

theorem Safe.le (h : Safe w k) : k ≤ 2 := by
  induction h with
  | nil => decide
  | bit _ b => exact b
  | gap _ ih => omega

theorem retBack (h : Safe w k) (s : Bits) :
    Goes (split (.back k) w s) (entry (w.reverse ◃ s)) := by
  induction h generalizing s with
  | nil =>
    have go (n : Nat) (hn : n < 2) (r : Bits) :
        Goes (split (.back n) [] r) (split (.back (n+1)) [] (false ∷ r)) :=
      goL (by simp [move,show n ≠ 2 by omega]) [] r
    have a : Goes (split (.back 2) [] (false ∷ false ∷ s))
        ⟨.resume,zeros,false ∷ false ∷ s⟩ := by
      have e := goR (q:=.back 2) (p:=.resume) (x:=false) (y:=false) rfl [] (false ∷ false ∷ s)
      simpa only [framed,put,blank,split,entry] using e
    have b : Goes ⟨.resume,zeros,false ∷ false ∷ s⟩ (entry s) := by
      have e := goR (q:=.resume) (p:=.first) (x:=false) (y:=false) rfl [] (false ∷ s)
      simpa only [framed,put,blank,split,entry] using e
    exact (go 0 (by decide) s).trans ((go 1 (by decide) _).trans (a.trans b))
  | @bit w k _ _ ih =>
    rw [List.reverse_cons,cat]
    exact (walkL (q:=.back k) (x:=true) (y:=true) (p:=.back 0) rfl w s).trans (ih _)
  | @gap w k h ih =>
    have ne : k ≠ 2 := by have := h.le; omega
    rw [List.reverse_cons,cat]
    exact (walkL (q:=.back k) (x:=false) (y:=false) (p:=.back (k+1))
      (by simp [move,ne]) w s).trans (ih _)

theorem shiftLeft (h : Safe w k) (s : Bits) :
    Goes (split (.inc k) w s) (entry (w.reverse ◃ decide (k=0) ∷ s)) := by
  induction h generalizing s with
  | nil =>
    have a := goL (q:=.inc 0) (p:=.inc 1) (x:=false) (y:=true) rfl [] s
    have b := goL (q:=.inc 1) (p:=.inc 2) (x:=false) (y:=false) rfl [] (true ∷ s)
    have c := goR (q:=.inc 2) (p:=.first) (x:=false) (y:=false) rfl [] (false ∷ true ∷ s)
    have d : Goes (split (.inc 2) [] (false ∷ true ∷ s)) (entry (true ∷ s)) := by
      simpa only [framed,put,blank,split,entry] using c
    exact a.trans (b.trans d)
  | @bit w k _ _ ih =>
    rw [List.reverse_cons,cat]
    exact (walkL (q:=.inc k) (x:=true) (y:=decide (k=0)) (p:=.inc 0) rfl w s).trans (ih _)
  | @gap w k h ih =>
    have ne : k ≠ 2 := by have := h.le; omega
    rw [List.reverse_cons,cat]
    exact (walkL (q:=.inc k) (x:=false) (y:=decide (k=0)) (p:=.inc (k+1))
      (by simp [move,ne]) w s).trans (ih _)

theorem transferBit {k n : Nat} {x : Bool} (h : move (.load k) x = rt (.put n) x)
    (e : decide (n=0) = x) (w : Word) (b : Bool) (s : Bits) :
    Goes (framed (.load k) w (x ∷ b ∷ s)) (split (.load n) w (x ∷ x ∷ s)) := by
  have a := goR h w (b ∷ s)
  have m : move (.put n) b = lt (.prev n) x := by simp [move,e]
  have t := goL m (x::w) s
  exact a.trans (t.trans (goL (q:=.prev n) (p:=.load n) (x:=x) (y:=x) rfl w (x ∷ s)))

theorem shiftRight (h : Safe w k) (b : Bool) (s : Bits) :
    Goes (split (.load k) w (b ∷ s)) (framed .scan [true] (w.reverse ◃ s)) := by
  induction h generalizing s b with
  | nil =>
    have a := transferBit (x:=false) (k:=0) (n:=1) rfl rfl [] b s
    have d := transferBit (x:=false) (k:=1) (n:=2) rfl rfl [] false (false ∷ s)
    have t := goR (q:=.load 2) (x:=false) (p:=.again1) (y:=false) rfl [] (false ∷ false ∷ false ∷ s)
    have e := goR (q:=.again1) (x:=false) (p:=.again2) (y:=false) rfl [false] (false ∷ false ∷ s)
    have f := goR (q:=.again2) (x:=false) (p:=.again3) (y:=false) rfl [false,false] (false ∷ s)
    have g := goR (q:=.again3) (x:=false) (p:=.scan) (y:=true) rfl [false,false,false] s
    have last := a.trans (d.trans (t.trans (e.trans (f.trans g))))
    simp only [framed,put,blank] at last
    exact last
  | @bit w k _ _ ih =>
    rw [List.reverse_cons,cat]
    exact (transferBit (x:=true) (k:=k) (n:=0) rfl rfl w b s).trans (ih _ _)
  | @gap w k h ih =>
    have ne : k ≠ 2 := by have := h.le; omega
    rw [List.reverse_cons,cat]
    exact (transferBit (x:=false) (k:=k) (n:=k+1) (by simp [move,ne]) rfl w b s).trans (ih _ _)

theorem increase (h : Safe w 0) (s : Bits) :
    Goes (framed (.one true) w (true ∷ s)) (entry (w.reverse ◃ true ∷ true ∷ s)) :=
  (goL (q:=.one true) (x:=true) (y:=true) (p:=.inc 0) rfl w s).trans (shiftLeft h _)
theorem noDecrease (h : Safe w 0) (s : Bits) :
    Goes (framed (.one false) w (true ∷ false ∷ s))
      (entry (w.reverse ◃ true ∷ false ∷ s)) := by
  have a := goR (q:=.one false) (x:=true) (y:=true) (p:=.dec) rfl w (false ∷ s)
  have b := goL (q:=.dec) (x:=false) (y:=false) (p:=.back 0) rfl (true::w) s
  have t := retBack (Safe.bit (k:=0) h (by decide)) (false ∷ s)
  rw [List.reverse_cons,cat] at t
  exact a.trans (b.trans t)
theorem decrease (h : Safe w 0) (s : Bits) :
    Goes (framed (.one false) w (true ∷ true ∷ s))
      (framed .scan [true] (w.reverse ◃ true ∷ s)) := by
  have a := goR (q:=.one false) (x:=true) (y:=true) (p:=.dec) rfl w (true ∷ s)
  have b := goL (q:=.dec) (x:=true) (y:=true) (p:=.decStart) rfl (true::w) s
  have c := goL (q:=.decStart) (x:=true) (y:=true) (p:=.load 0) rfl w (true ∷ s)
  exact a.trans (b.trans (c.trans (shiftRight h true _)))

#print axioms shiftLeft
#print axioms shiftRight

end TreeTape
