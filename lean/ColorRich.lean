import ColorAlphabet

/-! A free ultrafilter in which every large set contains boxes of
arbitrarily high dimension. Numeric codes only transport word data. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

open Blocks Maximal

def pair (i j : Nat) := (i+j)*(i+j)+i+1
def encode : Word → Nat
  | [] => 0
  | i::w => pair i (encode w)

def lengthOf (i : Nat) :=
  if h : ∃ w, encode w = i then (choose h).length else 0

theorem pairLT {i j x y} (h : i+j < x+y) : pair i j < pair x y := by
  have s := Nat.mul_le_mul h h
  change (i+j+1)*(i+j+1) ≤ (x+y)*(x+y) at s
  rw [Nat.succ_mul,Nat.mul_succ] at s
  unfold pair
  omega

theorem pairInj {i j x y} (h : pair i j = pair x y) : i = x ∧ j = y := by
  have e : i+j = x+y :=
    Nat.le_antisymm (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (pairLT a) h.symm))
      (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (pairLT a) h))
  unfold pair at h
  rw [e] at h
  omega

theorem inj {u v} (e : encode u = encode v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [encode,pair] at *
  | cons i u ih =>
    cases v with
    | nil => simp [encode,pair] at e
    | cons j v =>
      obtain ⟨rfl,t⟩ := pairInj e
      rw [ih t]

theorem measures (w) : lengthOf (encode w) = w.length := by
  have e : ∃ v, encode v = encode w := ⟨w,rfl⟩
  rw [lengthOf,dite_eq_left e,inj (choose_spec e)]

theorem pays (w : Word) : w.length ≤ encode w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    have r : i+encode w ≤ (i+encode w)*(i+encode w) := by
      by_cases p : 0 < i+encode w
      · have := Nat.mul_le_mul_left (i+encode w) (show 1 ≤ i+encode w from p)
        rwa [Nat.mul_one] at this
      omega
    rw [List.length_cons,encode,pair]
    omega

def Thick (a : Nat) (p : SetN) :=
  ∀ k, ∃ s, Fit a s ∧ k ≤ s.length ∧ Box a s (fun w => p (encode w))

def needs (a : Nat) : Collection := fun p => ¬Thick a (opp p)

theorem avoidAll {a} {l : List SetN} (h : From (needs a) l) :
    ∃ k, ∀ p ∈ l, ∀ s, Fit a s → k ≤ s.length →
      ¬Box a s (fun w => ¬p (encode w)) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨k,b⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    have g : ¬Thick a (opp p) := h _ List.mem_cons_self
    obtain ⟨j,t⟩ := Classical.not_forall.mp g
    refine ⟨k+j,?_⟩
    intro q u s v r e
    rcases List.mem_cons.mp u with rfl|d
    · exact t ⟨s,v,by omega,e⟩
    exact b q d s v (by omega) e

theorem zeros {a} (h : 0 < a) (k) : Good a (List.replicate k 0) := by
  intro i m
  rw [(List.mem_replicate.mp m).2]
  exact h

theorem rich {a} (h : 0 < a) :
    ∃ U, Ultra U ∧ ∀ p, U p → Thick a p := by
  have q : Joint (needs a) := by
    intro l e n
    obtain ⟨k,b⟩ := avoidAll e
    let C := fun w => l.map (fun p => decide (p (encode w)))
    have col (w) : C w ∈ words [true,false] l.length :=
      wordsMem (by simp [C]) (fun i _ => by cases i <;> simp)
    obtain ⟨s,g,t,c,v⟩ := multidimensional h (n+k) _ _ C col
    let z := List.replicate s.length 0
    have r : z.length = s.length := List.length_replicate
    have d := (fits g r (zeros h _)).2
    have y := pays (spread s z)
    have j := widthGE g
    refine ⟨encode (spread s z),by omega,?_⟩
    intro p w
    apply Classical.byContradiction
    intro o
    apply b p w s g (by omega)
    intro u m f a
    have i : C (spread s u) = C (spread s z) := (v u m f).trans (v z (zeros h _) r).symm
    have p' := List.map_inj_left.mp i p w
    rw [decide_eq_true a,decide_eq_false o] at p'
    cases p'
  obtain ⟨U,u,d⟩ := extend q
  exact ⟨U,u,fun p v => Classical.byContradiction (fun j => u.clean v (d (a:=opp p) (fun t =>
    j (fun k => by
      obtain ⟨s,g,l,r⟩ := t k
      exact ⟨s,g,l,fun w e b => Classical.byContradiction (r w e b)⟩))))⟩

end Alphabet

end
end TreeColors
