import DovetailSize

namespace Dovetail

theorem slotAt {A : Type} [DecidableEq A] {a : A} {l : List A} (e : a ∈ l) :
    l[l.idxOf a]? = some a := by
  have z := List.idxOf_lt_length_of_mem e
  rw [List.getElem?_eq_getElem z,List.getElem_idxOf z]

theorem inLeft {A : Type} {w : A} {l r : List A} {i : Nat} (e : l[i]? = some w) :
    (l ++ r)[i]? = some w := by
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp e
  rwa [List.getElem?_append_left h]

theorem inRight {A : Type} {w : A} {l r : List A} {i : Nat} (e : r[i]? = some w) :
    (l ++ r)[l.length+i]? = some w := by
  rwa [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem inBlock {A B : Type} {l : List A} {f : A → List B} {n : Nat}
    {a : A} {b : B} {i j : Nat} (same : ∀ x, (f x).length = n)
    (e : l[i]? = some a) (h : (f a)[j]? = some b) :
    (l.flatMap f)[i*n+j]? = some b := by
  induction l generalizing i with
  | nil => cases i <;> cases e
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      have z : x = a := Option.some.inj e
      rw [Nat.zero_mul,Nat.zero_add,z]
      exact inLeft h
    | succ i =>
      have t := inRight (l:=f x) (ih (i:=i) e)
      rw [same] at t
      rw [Nat.succ_mul,Nat.add_comm (i*n),Nat.add_assoc]
      exact t

theorem findWord {A : Type} [DecidableEq A] {letters s : List A}
    (h : ∀ a ∈ s, a ∈ letters) :
    (words letters s.length)[position letters s]? = some s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.length_cons,words,position]
    refine inBlock (fun c => (List.length_map _).trans (wordsLen letters _))
      (slotAt (h a List.mem_cons_self)) ?_
    rw [List.getElem?_map,ih (fun x m => h x (List.mem_cons_of_mem _ m))]
    rfl

theorem admittedCount (r) : (roster r).length = admitted r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [roster,List.length_append,batchCount,ih];rfl

theorem traceCount (r) : (trace r).length = size r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [trace,List.length_append,ih,roundSize,admittedCount];rfl

end Dovetail
