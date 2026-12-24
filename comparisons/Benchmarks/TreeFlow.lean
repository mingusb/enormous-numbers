import TreeControl
/-! Every step below runs on the particular binary table in TreeTape.
Infinite bit streams are a view of a finite tape padded with blank squares. -/
namespace TreeTape
open Dovetail BoardTransfer.Frame
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem select {qs : List Q} {ns : List (Nat × Nat)} (ok : rowsOK qs ns = true)
    {i : Nat} {q : Q} (h : qs[i]? = some q) :
    ∃ r, ns[i]? = some r ∧ correct q r = true := by
  induction qs generalizing i ns with
  | nil => simp at h
  | cons a l ih =>
    cases ns with
    | nil => cases ok
    | cons n ns =>
      have u := Bool.and_eq_true_iff.mp (show correct a n && rowsOK l ns = true from ok)
      cases i with
      | zero =>
        obtain rfl : a = q := Option.some.inj h
        exact ⟨n,rfl,u.1⟩
      | succ i => exact ih u.2 h

theorem lookup {h : Head} {q : Q} (hq : names[h.state]? = some q) :
    ∃ n, instruction machine h = action n ∧ fits (move q (h.right.headD false)) n = true := by
  obtain ⟨⟨a,b⟩,r,e⟩ := select allRows hq
  have u := Bool.and_eq_true_iff.mp e
  unfold instruction machine
  rw [List.getElem?_map,r]
  cases h.right.headD false
  · exact ⟨a,rfl,u.1⟩
  · exact ⟨b,rfl,u.2⟩

theorem lookup_go {h : Head} {q p : Q} {w d : Bool} (hq : names[h.state]? = some q)
    (ok : move q (h.right.headD false) = some (w,d,p)) :
    ∃ i, instruction machine h = .go w d i ∧ names[i]? = some p := by
  obtain ⟨n,hn,g⟩ := lookup hq
  rw [ok] at g
  simp only [fits,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,agrees] at g
  obtain ⟨⟨⟨pos,b⟩,d⟩,k⟩ := g
  exact ⟨_,by rw [hn,action,ite_eq_right (Nat.ne_of_gt pos),b,d],k⟩

theorem lookup_stop {h : Head} (hq : names[h.state]? = some .stop) :
    instruction machine h = .halt := by
  obtain ⟨n,e,ok⟩ := lookup hq
  have z : n = 0 := by simpa only [move,fits,beq_iff_eq] using ok
  rw [e,z]; rfl

abbrev Bits := Nat → Bool
def zeros : Bits := fun _ => false
def push (b : Bool) (s : Bits) : Bits := fun
  | 0 => b
  | i+1 => s i
infixr:65 " ∷ " => push
theorem blank : false ∷ zeros = zeros := by funext i; cases i <;> rfl
theorem asPush (s : Bits) : s 0 ∷ (fun i => s (i+1)) = s := by
  funext i; cases i <;> rfl
theorem bit_push (x : Bool) (l : List Bool) : bit (x::l) = x ∷ bit l := by
  funext i; cases i <;> rfl
theorem bit_head {l : List Bool} {x : Bool} {t : Bits}
    (h : bit l = x ∷ t) : l.headD false = x := by
  rw [←bit_zero,h]; rfl
theorem bit_rest {l : List Bool} {x : Bool} {t : Bits}
    (h : bit l = x ∷ t) : bit l.tail = t := by
  funext i; rw [bit_tail,h]; rfl

structure Config where
  q : Q
  l : Bits
  r : Bits

inductive Goes : Config → Config → Prop
  | right {q p : Q} {l r : Bits} {x w : Bool} (h : move q x = rt p w) :
      Goes ⟨q,l,x ∷ r⟩ ⟨p,w ∷ l,r⟩
  | left {q p : Q} {l r : Bits} {x y w : Bool} (h : move q x = lt p w) :
      Goes ⟨q,y ∷ l,x ∷ r⟩ ⟨p,l,y ∷ w ∷ r⟩
  | trans {a b c : Config} : Goes a b → Goes b c → Goes a c

def At (t : Nat) (u : Config) :=
  ∃ h : Head, run task t = some h ∧ names[h.state]? = some u.q ∧
    bit h.left = u.l ∧ bit h.right = u.r

theorem initial : At 0 ⟨.boot 0,zeros,zeros⟩ := by
  refine ⟨⟨0,[],[]⟩,rfl,rfl,?_,?_⟩ <;> funext i <;> cases i <;> rfl

theorem Goes.forward {a b : Config} {t : Nat} (m : Goes a b) (ht : At t a) :
    ∃ u, t < u ∧ At u b := by
  induction m generalizing t with
  | @right q p l r x w e =>
    obtain ⟨h,rn,loc,hl,hr⟩ := ht
    change bit h.left = l at hl
    change bit h.right = x ∷ r at hr
    obtain ⟨j,s,v⟩ := lookup_go (q:=q) (p:=p) (d:=true) (w:=w) loc (by rw [bit_head hr]; exact e)
    refine ⟨t+1,Nat.lt_succ_self _,⟨j,w::h.left,h.right.tail⟩,?_,v,?_,bit_rest hr⟩
    · rw [run,rn,step]; change (match instruction machine h with
        | .halt => none
        | .go z true k => some (Head.mk k (z :: h.left) h.right.tail)
        | .go z false k => some (Head.mk k h.left.tail (h.left.headD false :: z :: h.right.tail))) = _
      rw [s]
    · exact (bit_push _ _).trans (congrArg (push w) hl)
  | @left q p l r x y w e =>
    obtain ⟨h,rn,loc,hl,hr⟩ := ht
    change bit h.left = y ∷ l at hl
    change bit h.right = x ∷ r at hr
    obtain ⟨j,s,v⟩ := lookup_go (q:=q) (p:=p) (d:=false) (w:=w) loc (by rw [bit_head hr]; exact e)
    refine ⟨t+1,Nat.lt_succ_self _,⟨j,h.left.tail,h.left.headD false::w::h.right.tail⟩,?_,v,bit_rest hl,?_⟩
    · rw [run,rn,step]; change (match instruction machine h with
        | .halt => none
        | .go z true k => some (Head.mk k (z :: h.left) h.right.tail)
        | .go z false k => some (Head.mk k h.left.tail (h.left.headD false :: z :: h.right.tail))) = _
      rw [s]
    · change bit (h.left.headD false::w::h.right.tail) = y ∷ w ∷ r
      rw [bit_push,bit_push,bit_head hl,bit_rest hr]
  | trans _ _ ih jh =>
    obtain ⟨u,a,b⟩ := ih ht
    obtain ⟨v,c,d⟩ := jh b
    exact ⟨v,Nat.lt_trans a c,d⟩

theorem finish {t : Nat} {l r : Bits} (h : At t ⟨.stop,l,r⟩) :
    BBB 1000 > t := by
  obtain ⟨a,e,m,_,_⟩ := h
  refine fromRun ⟨t+1,?_⟩ (by rw [e]; simp)
  have z : instruction task.code a = .halt := lookup_stop m
  rw [run,e,step,z]

#print axioms Goes.forward
#print axioms finish
end TreeTape
