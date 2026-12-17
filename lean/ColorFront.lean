import ColorKeyScale

/-! Ramsey theory with no fixed arity. A well-founded decision tree
reads a finite, input-dependent prefix of any infinite sequence. -/
namespace TreeColors
open Classical
noncomputable section
namespace Front
open Ramsey

inductive Reader
  | endHere
  | ask (child : Nat → Reader)
open Reader

def append : Reader → Reader → Reader
  | endHere,t => t
  | ask h,t => ask (fun a => append (h a) t)

def many (t : Reader) : Nat → Reader
  | 0 => endHere
  | k+1 => append (many t k) t

def one := ask (fun _ => endHere)
def grow (t : Reader) := ask (fun a => many t (a+1))
def diag (t : Reader) := ask (fun a => repeatOp grow a t)
def block := diag (diag one)

/-- First unread position, for a reader started at i. -/
def reach : Reader → Rate → Nat → Nat
  | endHere,_,i => i
  | ask h,x,i => reach (h (x i)) x (i+1)

def sample (t : Reader) (x : Rate) := chunk (reach t x 0) x
def length (n : Nat) (f : Rate) := reach (many block (n+2)) f 0

def Found (n N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ n ≤ f 0 ∧ f (length n f - 1) < N ∧
    ∃ c, ∀ g, Increases g → g (reach block (f ∘ g) 0 - 1) < length n f →
      C (sample block (f ∘ g)) = c

def Counter (n N : Nat) := ∃ C, (∀ w, C w < n) ∧ ¬Found n N C
def run (n : Nat) := peak (Counter n)

end Front

def twentyEighthEntry := Front.run twentySeventhEntry

namespace Front
open Ramsey Reader

theorem chain (s t x i) : reach (append s t) x i = reach t x (reach s x i) := by
  induction s generalizing i with
  | endHere => rfl
  | ask f ih => exact ih (x i) (i+1)

theorem iter (t x k i) : reach (many t k) x i = repeatOp (reach t x) k i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [many,chain,ih,repeatOp]

theorem later (t x i) : i ≤ reach t x i := by
  induction t generalizing i with
  | endHere => exact Nat.le_refl _
  | ask f ih => exact Nat.le_trans (Nat.le_succ i) (ih (x i) (i+1))

theorem reads (x i) : i < reach block x i :=
  later _ x (i+1)

theorem slide (t x a b) : reach t x (a+b) = a + reach t (fun i => x (a+i)) b := by
  induction t generalizing b with
  | endHere => rfl
  | ask f ih => exact ih (x (a+b)) (b+1)

theorem starts (h x) :
    sample (ask h) x = x 0 :: sample (h (x 0)) (fun i => x (i+1)) := by
  have a : reach (ask h) x 0 = reach (h (x 0)) (fun i => x (i+1)) 0+1 := by
    have l := slide (h (x 0)) x 1 0
    rw [Nat.add_comm 1 (reach ..)] at l
    simp only [Nat.add_comm 1] at l
    exact l
  rw [sample,a,chunk,sample]

def Homogeneous (t : Reader) (C : Paint) (f : Rate) :=
  ∃ c, ∀ g, Increases g → C (sample t (f ∘ g)) = c

def Complete (t : Reader) := ∀ d (C : Paint), (∀ w, C w < d) →
  ∀ s : Stream, ∃ f, Increases f ∧ Homogeneous t C (s.val ∘ f)

def Refine (t : Nat → Reader) (C : Paint) (s z : Stream) :=
  s.val 0 < z.val 0 ∧ (∀ i, ∃ j, s.val j = z.val i) ∧
  ∀ g, Increases g →
    C (s.val 0 :: sample (t (s.val 0)) (z.val ∘ g)) =
    C (s.val 0 :: sample (t (s.val 0)) z.val)

theorem chooseTail {t : Nat → Reader} (h : ∀ a, Complete (t a)) {d C}
    (b : ∀ w, C w < d) (s : Stream) : ∃ z, Refine t C s z := by
  let tail := fun i => s.val (i+1)
  have e : Increases tail := fun i j l => s.property (Nat.succ_lt_succ l)
  obtain ⟨g,p,c,v⟩ := h (s.val 0) d (fun w => C (s.val 0::w)) (fun _ => b _) ⟨tail,e⟩
  exact ⟨⟨tail ∘ g,compose e p⟩,s.property (Nat.succ_pos (g 0)),
    fun i => ⟨_,rfl⟩,fun x a => (v x a).trans (v id increasingId).symm⟩

/-- Infinite Ramsey theorem for all well-founded readers. -/
theorem infinite (t : Reader) : Complete t := by
  induction t with
  | endHere =>
    intro d C b s
    exact ⟨id,increasingId,C [],fun _ _ => rfl⟩
  | ask t ih =>
    intro d C b s
    let z : Nat → Stream := Nat.rec s (fun _ a => choose (chooseTail ih b a))
    have step (i) : Refine t C (z i) (z (i+1)) := choose_spec (chooseTail ih b (z i))
    let x := fun i => (z i).val 0
    have xi : Increases x := increasesOfStep (fun i => (step i).1)
    have reachZ (i j) (l : i ≤ j) : ∀ a, ∃ u, (z i).val u = (z j).val a := by
      induction l with
      | refl => exact fun a => ⟨_,rfl⟩
      | @step j _ e =>
        intro a
        obtain ⟨m,h⟩ := (step j).2.1 a
        obtain ⟨r,u⟩ := e m
        exact ⟨r,u.trans h⟩
    let paint := fun i => C (x i :: sample (t (x i)) (z (i+1)).val)
    have fixColor (g : Rate) (l : Increases g) : C (sample (ask t) (x ∘ g)) = paint (g 0) := by
      let u := z (g 0+1)
      have w (j) : ∃ i, u.val i = x (g (j+1)) :=
        reachZ (g 0+1) (g (j+1)) (l (Nat.succ_pos _)) 0
      obtain ⟨e,h⟩ := Classical.axiomOfChoice w
      have inc : Increases e := by
        intro a b q
        apply reflect u.property
        rw [h,h]
        exact xi (l (Nat.succ_lt_succ q))
      have eq : (fun i => (x ∘ g) (i+1)) = u.val ∘ e :=
        funext (fun i => (h i).symm)
      rw [starts,eq]
      exact (step (g 0)).2.2 e inc
    obtain ⟨f,p,c,e⟩ := infiniteFiber paint (fun _ => b _)
    have inS (i) : ∃ j, s.val j = x (f i) := reachZ 0 (f i) (Nat.zero_le _) 0
    obtain ⟨u,w⟩ := Classical.axiomOfChoice inS
    have up : Increases u := by
      intro i j l
      apply reflect s.property
      rw [w,w]
      exact xi (p l)
    refine ⟨u,up,c,fun g a => ?_⟩
    have key : (s.val ∘ u) ∘ g = x ∘ (f ∘ g) := funext (fun i => w (g i))
    rw [key]
    exact (fixColor (f ∘ g) (compose p a)).trans (e _)

end Front

end
end TreeColors
