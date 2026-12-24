import TreeSeek
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {p : Nat} {l : List Nat} {P : Word} {r : Bits}

theorem Clean.bit (h : Clean P) : Clean (P ++ [true]) := by
  rw [Clean,List.reverse_append]
  exact .bit h (by decide)

theorem afterData (p : Nat) (l : List Nat) (w : Word) (r : Bits) :
    (addr p l ++ w) ◃ r = row p ◃ rows l ◃ false ∷ (w ◃ r) := by
  simp only [addr,cat,put]

def slot (a : Bool → Access) (w : Word) : Prop :=
  (∀ p l, Clean (addr p l ++ w)) ∧
  ∀ {p : Nat} {b : Bool}, opAt p = .data (a b) → ∀ l r,
    Goes (pos p l (w ◃ r)) (onR (.one b) (addr (p+1) l ++ w) r)

theorem unitRow (n : Nat) (r : Bits) : row n ◃ r = true ∷ (ones n ◃ false ∷ r) := by
  rw [row,cat,ones_s]; rfl

variable {a : Bool → Access}
theorem slot.add (s : slot a P) (h : opAt p = .data (a true)) (ok : p+1 < 333)
    (l : List Nat) (n : Nat) (r : Bits) :
    Goes (pos p l (P ◃ row n ◃ r)) (pos (p+1) l (P ◃ row (n+1) ◃ r)) := by
  apply (s.2 h l _).trans
  have t := increase (s.1 (p+1) l) (ones n ◃ false ∷ r)
  rw [List.reverse_reverse,afterData] at t
  rw [row_s,put,unitRow]
  exact t.trans (scanStart _ ok _)

theorem slot.zero (s : slot a P) (h : opAt p = .data (a false)) (ok : p+1 < 333)
    (l : List Nat) (r : Bits) :
    Goes (pos p l (P ◃ row 0 ◃ r)) (pos (p+1) l (P ◃ row 0 ◃ r)) := by
  apply (s.2 h l _).trans
  have t := noDecrease (s.1 (p+1) l) r
  rw [List.reverse_reverse,afterData] at t
  exact t.trans (scanStart _ ok _)

theorem slot.sub (s : slot a P) (h : opAt p = .data (a false)) (ok : p+2 < 333)
    (l : List Nat) (n : Nat) (r : Bits) :
    Goes (pos p l (P ◃ row (n+1) ◃ r)) (pos (p+2) l (P ◃ row n ◃ r)) := by
  apply (s.2 h l _).trans
  have t := decrease (s.1 (p+1) l) (ones n ◃ false ∷ r)
  rw [List.reverse_reverse,afterData] at t
  rw [row_s,put,unitRow]
  exact t.trans (scanSkip _ ok _)

theorem accum : slot (fun b => .reg b 0) [] := by
  constructor
  · intro p l; rw [List.append_nil]; exact cleanAddr _ _
  · intro p b h l r; rw [List.append_nil]; exact toData h l r

theorem temp (n : Nat) : slot (fun b => .reg b 1) (row n) := by
  constructor
  · intro p l; exact (cleanAddr p l).row' _
  · intro p b h l r
    apply (toData h l _).trans
    exact scanRow (q:=.skipA b) rfl rfl _ _ _

theorem findRows (q : Nat → Q) (step : ∀ i, move (q (i+1)) true = rt (q (i+1)) true)
    (sep : ∀ i, move (q (i+1)) false = rt (q i) false)
    (k : Nat) (ks : List Nat) (P : Word) (r : Bits) :
    Goes (onR (q (ks.length+1)) P (row k ◃ rows ks ◃ r))
      (onR (q 0) (P ++ rows (k::ks)) r) := by
  induction ks generalizing k P with
  | nil =>
    simp only [rows,List.append_nil]
    exact scanRow (step 0) (sep 0) P k r
  | cons m ks ih =>
    apply (scanRow (step (ks.length+1)) (sep _) P k _).trans
    rw [show rows (k::m::ks) = row k ++ rows (m::ks) by rfl,← List.append_assoc]
    rw [rows,cat]
    exact ih m _

theorem guarded (k m : Nat) (ks : List Nat) :
    slot (fun b => .reg b (ks.length+2)) (rows (k::m::ks) ++ [true]) := by
  constructor
  · intro p l
    rw [← List.append_assoc]
    exact ((cleanAddr p l).rows' _).bit
  · intro p b h l r
    rw [cat,← List.append_assoc]
    apply (toData h l _).trans
    rw [rows,cat]
    apply (findRows (.find b) (by intro i; rfl) (by intro i; rfl) k (m::ks) _ _).trans
    exact readR (q:=.find b 0) (p:=.one b) (x:=true) (y:=true) rfl _ _

theorem cursor {a : Access} (e : findFirst a = .cursor a false) (h : opAt p = .data a)
    (l : List Nat) (k : Nat) (ks : List Nat) (r : Bits) :
    Goes (pos p l (rows (k::ks) ◃ false ∷ r))
        (onR (.cursor a true) (addr (p+1) l ++ rows (k::ks)) (false ∷ r)) := by
  apply (toData h l _).trans
  rw [e,rows,cat,← List.append_assoc]
  exact scanBlock (.cursor a) (by intro z; cases z <;> rfl) rfl _ _ _ _ false

theorem selected (k : Nat) (ks : List Nat) :
    slot Access.here (rows (k::ks) ++ [false]) := by
  constructor
  · intro p l
    rw [rows,← List.append_assoc,← List.append_assoc]
    exact (cleanAddr p l).block _ _
  · intro p b h l r
    rw [cat,← List.append_assoc]
    apply (cursor rfl h l k ks r).trans
    exact readR (q:=.cursor (.here b) true) (p:=.one b) (x:=false) (y:=false) rfl _ _

theorem restore {q : Q} {x y : Bool} (h : move q x = lt (.back 0) y) (e : Clean P) (r : Bits) :
    Goes (onR q P (x ∷ r)) (entry (P ◃ y ∷ r)) := by
  have a := retBack e (y ∷ r)
  rw [List.reverse_reverse] at a
  exact (goL h _ _).trans a

theorem mark {p : Nat} (l : List Nat) (k m : Nat) (ks : List Nat) (r : Bits)
    (h : opAt p = .data (.mark (ks.length+2))) (ok : p+1 < 333) :
    Goes (pos p l (rows (k::m::ks) ◃ true ∷ r)) (pos (p+1) l (rows (k::m::ks) ◃ false ∷ r)) := by
  apply (toData h l _).trans
  rw [rows,cat]
  apply (findRows .marker (by intro i; rfl) (by intro i; rfl) k (m::ks) _ _).trans
  apply (restore (q:=.marker 0) (x:=true) (y:=false) rfl ((cleanAddr _ _).rows' _) _).trans
  rw [afterData]
  exact scanStart _ ok _

theorem unmark {p : Nat} (l : List Nat) (k : Nat) (ks : List Nat) (r : Bits)
    (h : opAt p = .data .unmark) (ok : p+1 < 333) :
    Goes (pos p l (rows (k::ks) ◃ false ∷ r)) (pos (p+1) l (rows (k::ks) ◃ true ∷ r)) := by
  apply (cursor rfl h l k ks r).trans
  apply (restore (q:=.cursor .unmark true) (x:=false) (y:=true) rfl ((cleanAddr _ _).rows' _) _).trans
  rw [afterData]
  exact scanStart _ ok _

#print axioms guarded
#print axioms selected
#print axioms mark

end TreeTape
