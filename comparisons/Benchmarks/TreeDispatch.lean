import TreeShift
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def ones (n : Nat) : Word := List.replicate n true
def row (n : Nat) : Word := ones (n+1) ++ [false]
def rows : List Nat → Word
  | [] => []
  | n::l => row n ++ rows l

theorem ones_s (n) : ones (n+1) = true :: ones n := rfl
theorem one_end (n) : ones (n+1) = ones n ++ [true] := by
  simp [ones,List.replicate_succ']
theorem add_ones (n k : Nat) : ones (n+k) = ones n ++ ones k := by
  induction k with
  | zero => simp [ones]
  | succ k ih => rw [← Nat.add_assoc,one_end,ih,one_end k,List.append_assoc]
theorem row_s (n) : row (n+1) = true :: row n := rfl
theorem rows_add (u v) : rows (u ++ v) = rows u ++ rows v := by
  induction u <;> simp [rows, *,List.append_assoc]

def station (p : Nat) (s : Bits) := framed (.fetch p) [] (false ∷ (row p ◃ s))
theorem fetch (p : Nat) (op : Instr) (e : opAt p = op) :
    move (.fetch p) false = dispatch p op := by simp [move,e]

-- The scan may already have passed one bit when a decrement skips an instruction.
theorem scanned (p : Nat) (ok : p < 333) (s : Bits) (l r : Nat) (len : l+r=p+1) :
    Goes (framed .scan (ones l) (ones r ◃ false ∷ s)) (station p s) := by
  have endScan (l r : Nat) (h : l+r=p+1) :
      Goes (framed .scan (ones l) (ones r ◃ false ∷ s))
        (split .drop (ones (p+1)) (false ∷ s)) := by
    induction r generalizing l with
    | zero =>
      rw [Nat.add_zero] at h
      subst l
      exact goL (q:=.scan) (p:=.drop) (x:=false) (y:=false) rfl _ _
    | succ r ih =>
      exact (goR (q:=.scan) (p:=.scan) (x:=true) (y:=true) rfl (ones l)
        (ones r ◃ false ∷ s)).trans (ih (l+1) (by omega))
  have drop := goL (q:=.drop) (p:=.fetch 0) (x:=true) (y:=true) rfl (ones p) (false ∷ s)
  have back (i n : Nat) (h : i+n=p) :
      split (.fetch i) (ones n) (row i ◃ s) = station p s ∨
      Goes (split (.fetch i) (ones n) (row i ◃ s)) (station p s) := by
    induction n generalizing i with
    | zero => subst p; exact .inl rfl
    | succ n ih =>
      have g := walkL (q:=.fetch i) (p:=.fetch (i+1)) (x:=true) (y:=true)
        (by simp [move,show i+1 < 333 by omega]) (ones n) (row i ◃ s)
      right
      rcases ih (i+1) (by omega) with e|k
      · rw [← e]; exact g
      · exact g.trans k
  have pref := (endScan l r len).trans drop
  rcases back 0 p (by omega) with e|k
  · rw [← e]; exact pref
  · exact pref.trans k

theorem scanStart (p : Nat) (ok : p < 333) (s : Bits) :
    Goes (entry (row p ◃ s)) (station p s) := by
  have a : Goes (entry (row p ◃ s)) (framed .scan [] (row p ◃ s)) := by
    have e := goR (q:=.first) (p:=.scan) (x:=false) (y:=false) rfl [] (row p ◃ s)
    simpa only [framed,put,blank,entry] using e
  apply a.trans
  rw [row,cat]
  exact scanned p ok s 0 (p+1) (by omega)
theorem scanSkip (p : Nat) (ok : p+1 < 333) (s : Bits) :
    Goes (framed .scan [true] (row p ◃ s)) (station (p+1) s) := by
  rw [row,cat]
  exact scanned (p+1) ok s 1 (p+1) (by omega)

def printing (k : Nat) (r : Bits) := framed (writer k) [] (false ∷ r)
theorem printWord (n : Nat) (r : Bits) (z : Config) (g : Goes (entry (ones n ◃ r)) z) :
    Goes (printing n r) z := by
  induction n generalizing r with
  | zero => exact g
  | succ n ih =>
    rw [one_end,cat] at g
    exact (goL (q:=.write (n+1)) (p:=writer n) (x:=false) (y:=true) rfl [] r).trans
      (ih (true ∷ r) g)
theorem printPc {p : Nat} (ok : p < 333) (s : Bits) :
    Goes (printing (p+1) (false ∷ s)) (station p s) := by
  apply printWord
  have h := scanStart p ok s
  rw [row,cat] at h
  exact h

theorem erase (p : Nat) (q : Q) (s : Bits) (h : move q true = rt q false) (z : Config)
    (g : Goes (framed q [] (false ∷ s)) z) : Goes (framed q [] (row p ◃ s)) z := by
  induction p with
  | zero =>
    have a := goR h [] (false ∷ s)
    simp only [framed,put,blank] at a
    exact a.trans g
  | succ p ih =>
    have a := goR h [] (row p ◃ s)
    simp only [framed,put,blank] at a
    exact a.trans ih
theorem goJump {p n : Nat} (h : opAt p = .jump n) (ok : n < 333) (s : Bits) :
    Goes (station p s) (station n s) := by
  have e := fetch p _ h
  rw [dispatch] at e
  split at e
  · have a := goR e [] (row p ◃ s)
    simp only [framed,put,blank] at a
    apply a.trans
    apply erase p (.erase n) s rfl
    exact (goL (q:=.erase n) (p:=writer (n+1)) (x:=false) (y:=false) rfl [] s).trans (printPc ok s)
  · rename_i hlt
    apply (goL e [] (row p ◃ s)).trans
    apply printWord (n-p-1) (true ∷ (row p ◃ s))
    have l : row n = ones (n-p-1) ++ true :: row p := by
      rw [row,row,← List.cons_append,← ones_s,← List.append_assoc,← add_ones]
      rw [show n-p-1+(p+1+1)=n+1 by omega]
    have g := scanStart n ok s
    conv at g => lhs; arg 1; rw [l,cat]
    exact g
theorem goCall {p n : Nat} (h : opAt p = .call n) (ok : n < 333) (s : Bits) :
    Goes (station p s) (station n (row (p+1) ◃ s)) := by
  have a := goL (q:=.fetch p) (p:=.call n) (x:=false) (y:=true) (fetch _ _ h) [] (row p ◃ s)
  have b := goL (q:=.call n) (p:=writer (n+1)) (x:=false) (y:=false) rfl [] (row (p+1) ◃ s)
  exact a.trans (b.trans (printPc ok _))
theorem goRet {p n : Nat} {b : Bool} (h : opAt p = .ret b) (ok : n+b.toNat < 333) (s : Bits) :
    Goes (station p (row n ◃ s)) (station (n+b.toNat) s) := by
  have a := goR (q:=.fetch p) (p:=.ret b) (x:=false) (y:=false) (fetch _ _ h) [] (row p ◃ row n ◃ s)
  simp only [framed,put,blank] at a
  apply a.trans
  apply erase p (.ret b) _ rfl
  apply (goR (q:=.ret b) (p:=.scan) (x:=false) (y:=b) rfl [] (row n ◃ s)).trans
  cases b
  · simp only [framed,put,blank]
    have g := scanned n ok s 0 (n+1) (by omega)
    rw [row,cat]
    exact g
  · exact scanSkip n ok s
theorem goHalt {p : Nat} (h : opAt p = .halt) (s : Bits) :
    Goes (station p s) (framed .stop [false] (row p ◃ s)) :=
  goR (q:=.fetch p) (p:=.stop) (x:=false) (y:=false) (fetch _ _ h) [] (row p ◃ s)
#print axioms goJump
#print axioms goCall
#print axioms goRet

end TreeTape
