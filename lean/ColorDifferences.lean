import ColorReset

namespace TreeColors
open Classical
noncomputable section
namespace Reset
open Vectors

abbrev Signal (d) := Vec d → Bool
variable {d : Nat}
def silent : Signal d := fun _ => false
def delta (a : Vec d) (f : Signal d) : Signal d := fun x => f (plus x a) ^^ f x
def applyAll : List (Vec d) → Signal d → Signal d
  | [],f => f
  | a::l,f => delta a (applyAll l f)

theorem swap (a b : Vec d) (f) :
    delta a (delta b f) = delta b (delta a f) := by
  funext x
  have e : plus (plus x a) b = plus (plus x b) a := by
    funext;simp [plus,Nat.add_right_comm]
  simp only [delta,e]
  cases f (plus x a) <;> cases f (plus x b) <;> simp

theorem cross (a : Vec d) (l) (f) : applyAll l (delta a f) = delta a (applyAll l f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [applyAll,ih,swap,applyAll]

theorem commute (a b : Vec d) (m) (f) :
    repeatOp (delta a) m (delta b f) = delta b (repeatOp (delta a) m f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatOp,ih,swap,repeatOp]

theorem flat (f : Signal d) (h : ∀ i, delta (axis i) f = silent) (a) :
    delta a f = silent := by
  suffices ∀ x, f (plus x a) = f x by funext;simp [delta,this,silent]
  intro x
  generalize e : norm a = k
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    by_cases t : ∃ i, 0 < a i
    · obtain ⟨i,v⟩ := t
      obtain ⟨u,rfl⟩ := take v
      rw [normAdd,mass] at e
      have q := congrFun (h i) (plus x u)
      simp [delta,silent] at q
      rw [show plus x (plus u (axis i)) = plus (plus x u) (axis i) by
        funext; simp [plus,Nat.add_assoc],q]
      exact ih (norm u) (by omega) _ rfl
    have u : plus x a = x := by
      funext i
      have y : a i = 0 := Nat.eq_zero_of_not_pos (fun j => t ⟨_,j⟩)
      simp [plus,y]
    rw [u]

def bound (b : Vec d) (f : Signal d) :=
  ∀ i, repeatOp (delta (axis i)) (b i+1) f = silent

theorem vanish {b : Vec d} {f} (h : bound b f) (l) (t : norm b < l.length) :
    applyAll l f = silent := by
  induction l generalizing b f with
  | nil => simp at t
  | cons a l ih =>
    rw [applyAll]
    apply flat
    intro i
    rw [← cross]
    by_cases s : 0 < b i
    · obtain ⟨v,rfl⟩ := take s
      rw [normAdd,mass,List.length_cons] at t
      apply ih (b:=v) _ (by omega)
      intro j
      have r := h j
      by_cases e : j=i
      · subst j
        rw [plus,axis,ite_eq_left rfl,turn] at r
        exact r
      rw [commute]
      rw [plus,axis,ite_eq_right e,Nat.add_zero] at r
      rw [r]
      rfl
    have z := h i
    rw [Nat.eq_zero_of_not_pos s] at z
    change delta (axis i) f = silent at z
    rw [z]
    have q (w : List (Vec d)) : applyAll w silent = silent := by
      induction w with
      | nil => rfl
      | cons a w v => rw [applyAll,v];rfl
    exact q l

def scale (a : Vec d) (m : Nat) : Vec d := fun i => m*a i

theorem twice (a : Vec d) (f) :
    delta a (delta a f) = delta (plus a a) f := by
  funext x
  have e : plus (plus x a) a = plus x (plus a a) := by funext;simp [plus,Nat.add_assoc]
  simp only [delta,e,Bool.xor_assoc]
  cases f (plus x a) <;> simp

theorem additive {A : Type} (g : A → A) (m n) (x) :
    repeatOp g (m+n) x = repeatOp g n (repeatOp g m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,repeatOp,ih,repeatOp]

theorem binary (a : Vec d) (t) (f) :
    repeatOp (delta a) (2^t) f = delta (scale a (2^t)) f := by
  induction t generalizing f with
  | zero => rw [show scale a (2^0) = a by funext;simp [scale]];rfl
  | succ t ih =>
    have e : scale a (2^t+2^t) = plus (scale a (2^t)) (scale a (2^t)) := by
      funext;simp [scale,plus,Nat.add_mul]
    rw [Nat.pow_succ,Nat.mul_two,additive,ih,ih,twice,e]

def pulse (t : Nat) : Signal d := fun x => decide (back t x)

theorem fixed (a : Vec d) (t) : repeatOp (delta a) (2^t) (pulse t) = silent := by
  rw [binary]
  funext x
  have e : back t (plus x (scale a (2^t))) ↔ back t x :=
    forall_congr' (fun i => (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ (a i))).symm)
  simp [delta,pulse,e,silent]

theorem whenNone (l : List (Vec d)) (f : Signal d) (x : Vec d)
    (h : ∀ s, s.Sublist l → f (plus x (sumOf s)) = false) : applyAll l f x = false := by
  induction l generalizing x with
  | nil =>
    have e := h [] (List.Sublist.refl _)
    rw [sumOf,show plus x empty = x by funext;simp [plus,empty]] at e
    exact e
  | cons a l ih =>
    have e : applyAll l f (plus x a) = false := by
      apply ih
      intro s p
      have r := h (a::s) (p.cons_cons _)
      rw [show plus (plus x a) (sumOf s) = plus x (plus a (sumOf s)) by funext;simp [plus,Nat.add_assoc]]
      exact r
    rw [applyAll,delta,e,ih x (fun s p => h s (p.cons a))]
    rfl

theorem odd {t} {l : List (Vec d)} (h : free t l) :
    applyAll l (pulse t) empty = true := by
  induction l with
  | nil => simp [applyAll,pulse,back,empty]
  | cons a l ih =>
    have q : applyAll l (pulse t) (plus empty a) = false := by
      apply whenNone
      intro s p
      have z := h (a::s) (p.cons_cons _) (by simp)
      rw [show plus empty a = a by funext;simp [plus,empty]]
      simp [pulse,show ¬back t (plus a (sumOf s)) from z]
    rw [applyAll,delta,q,ih (fun s p => h s (p.cons a))]
    rfl

theorem lengthBound {t} {l : List (Vec d)} (h : free t l) :
    l.length ≤ d*(2^t-1) := by
  have r : 0 < 2^t := Nat.two_pow_pos _
  have q : bound (fun _ : Fin d => 2^t-1) (pulse t) := by
    intro i
    rw [Nat.sub_add_cancel r]
    exact fixed _ _
  apply Nat.le_of_not_lt
  intro p
  have e := vanish q l (by simpa [norm,Wire.const] using p)
  have w := odd h
  rw [e] at w
  contradiction

end Reset

end
end TreeColors
