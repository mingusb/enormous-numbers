import ColorStackSize

namespace TreeColors
open Classical
noncomputable section
namespace Relabel
open Vectors Ideals

abbrev Sheet := (d : Nat) × Poly d

variable {d e : Nat}

def Injects (f : Fin d → Fin e) := ∀ i j, f i = f j → i = j
def Ordered (f : Fin d → Fin e) := ∀ i j, i.val < j.val → (f i).val < (f j).val

def send (f : Fin d → Fin e) (x : Vec d) : Vec e := fun j =>
  if h : ∃ i, f i = j then x (choose h) else 0

def rename (f : Fin d → Fin e) (p : Poly d) : Poly e :=
  fun y => decide (∃ x, p x = true ∧ send f x = y)

inductive Made (G : Sheet → Prop) : {d : Nat} → Poly d → Prop
  | nil {d : Nat} : Made G (d:=d) (fun _ => false)
  | gen {d : Nat} {p : Poly d} : G ⟨d,p⟩ → Made G p
  | add {d : Nat} {p q : Poly d} : Made G p → Made G q → Made G (Ideals.add p q)
  | mul {d : Nat} {p : Poly d} (a) : Made G p → Made G (shift a p)
  | move {d e : Nat} {p : Poly d} {f : Fin d → Fin e} :
      Injects f → Made G p → Made G (rename f p)

def Old (s : Nat → Sheet) (i) (p : Sheet) := ∃ j < i, s j = p
def Bounds (t : Nat) (p : Sheet) := p.1 ≤ t^3 ∧ Small t p.2
def Play (n k) (s : Nat → Sheet) :=
  ∀ i, i < k → Bounds (n+i) (s i) ∧ ¬Made (Old s i) (s i).2

def run (n) := peak (fun k => ∃ s, Play n k s)

end Relabel

def fortySecondEntry := Relabel.run fortyFirstEntry

namespace Relabel
open Vectors Ideals
variable {d e : Nat} {f : Fin d → Fin e}

theorem Ordered.one (a : Ordered f) : Injects f := by
  intro i j v
  apply Fin.ext
  have h := a i j
  have w := a j i
  rw [v] at h w
  omega

theorem atImage (u : Injects f) (x : Vec d) (i) : send f x (f i) = x i := by
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  rw [send,dite_eq_left h,u _ _ (choose_spec h)]

theorem respects {x y : Vec d} (e : Before x y) (a : Ordered f) :
    Before (send f x) (send f y) := by
  obtain ⟨i,g,t⟩ := e
  refine ⟨f i,by rw [atImage a.one,atImage a.one];exact g,?_⟩
  intro j w
  by_cases p : ∃ r, f r = j
  · obtain ⟨r,rfl⟩ := p
    rw [atImage a.one,atImage a.one]
    apply t
    have z : i ≠ r := fun v => by subst i;omega
    have h := a r i
    omega
  rw [send,send,dite_eq_right p,dite_eq_right p]

theorem mainTerm {p : Poly d} {x} (l : Lead p x) (a : Ordered f) :
    Lead (rename f p) (send f x) := by
  refine ⟨decide_eq_true ⟨x,l.1,rfl⟩,?_⟩
  intro z h
  obtain ⟨y,t,rfl⟩ := of_decide_eq_true h
  exact (l.2 _ t).imp (congrArg (send f)) (fun r => respects r a)

theorem subsequence (x : Vec d) (y : Vec e) (h : Words.Fits (List.ofFn x) (List.ofFn y)) :
    ∃ g : Fin d → Fin e, Ordered g ∧ ∀ i, x i ≤ y (g i) := by
  induction e generalizing d with
  | zero =>
    have v := h.short
    rw [List.length_ofFn,List.length_ofFn] at v
    obtain rfl : d = 0 := by omega
    exact ⟨id,fun _ _ u => u,fun i => Fin.elim0 i⟩
  | succ e ih =>
    cases d with
    | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ d =>
      rw [List.ofFn_succ (f:=y)] at h
      have skip (t : Words.Fits (List.ofFn x) (List.ofFn (fun j : Fin e => y j.succ))) :
          ∃ g : Fin (d+1) → Fin (e+1), Ordered g ∧ ∀ i, x i ≤ y (g i) := by
        obtain ⟨g,a,b⟩ := ih _ _ t
        exact ⟨fun i => (g i).succ,fun i j l => Nat.succ_lt_succ (a i j l),b⟩
      rw [List.ofFn_succ] at h
      cases h with
      | drop t => apply skip;rw [List.ofFn_succ];exact t
      | keep a t =>
        obtain ⟨g,b,c⟩ := ih _ _ t
        let r : Fin (d+1) → Fin (e+1) := Fin.cases (0 : Fin (e+1)) (fun i => (g i).succ)
        refine ⟨r,?_,?_⟩
        · intro i j l
          induction j using Fin.cases with
          | zero => exact False.elim (Nat.not_lt_zero _ l)
          | succ j =>
            induction i using Fin.cases with
            | zero => exact Nat.succ_pos _
            | succ i => exact Nat.succ_lt_succ (b i j (Nat.lt_of_succ_lt_succ l))
        intro i
        induction i using Fin.cases with
        | zero => exact a
        | succ i => exact c i

theorem stretch (x : Vec d) (y : Vec e) (h : Words.Fits (List.ofFn x) (List.ofFn y)) :
    ∃ f : Fin d → Fin e, Ordered f ∧ Fits (send f x) y := by
  obtain ⟨g,a,b⟩ := subsequence x y h
  refine ⟨g,a,?_⟩
  intro j
  unfold send
  split
  next v => have z := b (choose v);rw [choose_spec v] at z;exact z
  exact Nat.zero_le _

end Relabel

end
end TreeColors
