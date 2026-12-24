import TreeDispatch
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000


def onR (q : Q) (P : Word) (s : Bits) := framed q P.reverse s
def Clean (P : Word) := Safe P.reverse 0

theorem readR {q p : Q} {x y : Bool} (h : move q x = rt p y) (P : Word) (r : Bits) :
    Goes (onR q P (x ∷ r)) (onR p (P ++ [y]) r) := by
  rw [onR,onR,List.reverse_append]
  exact goR h _ _

theorem scanOnes {q p : Q} (h : move q true = rt q true)
    (e : move q false = rt p false) (P : Word) (n : Nat) (r : Bits) :
    Goes (onR q P (ones n ◃ false ∷ r)) (onR p (P ++ ones n ++ [false]) r) := by
  induction n generalizing P with
  | zero =>
    simpa only [show ones 0 = [] from rfl,List.append_nil,put,Clean,List.nil_append] using readR e P r
  | succ n ih =>
    rw [ones_s,put]
    apply (readR h P _).trans
    simpa only [List.append_assoc,List.singleton_append,put] using ih (P ++ [true])

theorem scanRow {q p : Q} (h : move q true = rt q true)
    (e : move q false = rt p false) (P : Word) (n : Nat) (r : Bits) :
    Goes (onR q P (row n ◃ r)) (onR p (P ++ row n) r) := by
  rw [row,cat,← List.append_assoc]
  exact scanOnes h e P _ _

theorem scanBlock (q : Bool → Q) (one : ∀ z, move (q z) true = rt (q false) true)
    (sep : move (q false) false = rt (q true) false) (P : Word) (n : Nat) (l : List Nat)
    (r : Bits) (z : Bool) :
    Goes (onR (q z) P (row n ◃ rows l ◃ r)) (onR (q true) (P ++ row n ++ rows l) r) := by
  induction l generalizing P n z with
  | nil =>
    rw [rows,List.append_nil,row,ones_s,cat,put]
    apply (readR (one z) P _).trans
    simpa only [List.append_assoc,List.singleton_append,put] using
      scanOnes (one false) sep (P ++ [true]) n r
  | cons m l ih =>
    have g : Goes (onR (q z) P (row n ◃ rows (m::l) ◃ r))
        (onR (q true) (P ++ row n) (rows (m::l) ◃ r)) := by
      rw [row,ones_s,cat,put]
      apply (readR (one z) P _).trans
      simpa only [List.append_assoc,List.singleton_append,put] using
        scanOnes (one false) sep (P ++ [true]) n (rows (m::l) ◃ r)
    apply g.trans
    rw [rows,cat,← List.append_assoc]
    exact ih _ _ true

def addr (p : Nat) (l : List Nat) := row p ++ rows l ++ [false]
def pos (p : Nat) (l : List Nat) (tape : Bits) := station p (rows l ◃ false ∷ tape)
theorem toData {p : Nat} {a : Access} (h : opAt p = .data a) (l : List Nat) (tape : Bits) :
    Goes (pos p l tape) (onR (findFirst a) (addr (p+1) l) tape) := by
  have t := readR (p:=.addr a false) (y:=true) (fetch p _ h) [] (row p ◃ rows l ◃ false ∷ tape)
  apply t.trans
  have b := scanBlock (.addr a) (by intro z; cases z <;> rfl) rfl [true] p l (false ∷ tape) false
  apply b.trans
  exact readR (p:=findFirst a) (q:=.addr a true) (x:=false) (y:=false) rfl _ tape

theorem cleanOnes {P : Word} (h : Clean P) (n : Nat) (k : Nat) (e : k ≤ 2) :
    Safe (P ++ ones (n+1)).reverse k := by
  rw [one_end,← List.append_assoc,List.reverse_append]
  apply Safe.bit _ e
  change Clean (P ++ ones n)
  induction n with
  | zero => simpa only [show ones 0 = [] from rfl,List.append_nil,put,Clean,List.nil_append] using h
  | succ n ih =>
    rw [Clean,one_end,← List.append_assoc,List.reverse_append]
    exact .bit ih (by decide)

theorem Clean.row' {P : Word} (h : Clean P) (n : Nat) :
    Clean (P ++ row n) := by
  rw [Clean,row,← List.append_assoc,List.reverse_append]
  exact .gap (cleanOnes h n 1 (by decide))
theorem Clean.rows' {P : Word} (h : Clean P) (l : List Nat) :
    Clean (P ++ rows l) := by
  induction l generalizing P with
  | nil => simpa only [rows,List.append_nil] using h
  | cons n l ih =>
    rw [rows,← List.append_assoc]
    exact ih (h.row' _)
theorem Clean.block {P : Word} (h : Clean P) (n : Nat) (l : List Nat) :
    Clean (P ++ row n ++ rows l ++ [false]) := by
  induction l generalizing P n with
  | nil =>
    rw [rows,List.append_nil,Clean,row,← List.append_assoc,List.reverse_append,List.reverse_append]
    exact .gap (.gap (cleanOnes h n 2 (by decide)))
  | cons m l ih =>
    rw [rows,← List.append_assoc]
    exact ih (h.row' _) _
theorem cleanAddr (p : Nat) (l : List Nat) : Clean (addr p l) := by
  exact Clean.block (P:=[]) Safe.nil p l


end TreeTape
