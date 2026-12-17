import ColorPattern

namespace TreeColors
noncomputable section
namespace Orders
open Perm

def line (s : Bool) : Nat → Perm
  | 0 => point
  | n+1 => fork s point (line s n)

theorem length (s n) : width (line s n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [line,width,ih,width]; omega

theorem slope {n i j} (s) (l : i < j) (t : j < n+1) :
    inv (line s n) i j = s := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [line,inv,width,ite_eq_right (by omega : ¬j < 1)]
    split
    · rfl
    exact ih (by omega) (by omega)

theorem intoRight {p q t s f} (h : Witness p (fork s q t) f)
    (e : width q ≤ f 0) : Witness p t (fun i => f i-width q) := by
  have m (j) (l : j < width p) : width q ≤ f j := by
    cases j with
    | zero => exact e
    | succ j => exact Nat.le_trans e (Nat.le_of_lt (h.2 0 _ (Nat.succ_pos _) l).1)
  constructor
  · intro i l
    have u := h.1 i l
    rw [width] at u
    dsimp only
    have v := m _ l
    omega
  intro i j l r
  have a := m i (by omega)
  have b := m j r
  obtain ⟨c,v⟩ := h.2 i j l r
  rw [inv,ite_eq_right (Nat.not_lt.mpr b),ite_eq_right (Nat.not_lt.mpr a)] at v
  exact ⟨by dsimp only; omega,v⟩

/-- If an embedding starts in the first run of the target, the entire
first run stays there. The rest must go into the second block. -/
theorem aligned {a b u v s f}
    (h : Witness (fork s (line (!s) a) u) (fork s (line (!s) b) v) f)
    (e : f 0 < b+1) : a ≤ b ∧ Pattern u v := by
  have base : width (fork s (line (!s) a) u) = a+1+width u := by rw [width,length]
  have top : width (fork s (line (!s) b) v) = b+1+width v := by rw [width,length]
  have head (i) (l : i < a+1) : f i < b+1 := by
    by_cases w : i = 0
    · rw [w]; exact e
    apply Nat.lt_of_not_ge
    intro c
    have z := (h.2 0 i (by omega) (by omega)).2
    rw [inv,length,ite_eq_left l,slope (!s) (by omega) l,
      inv,length,ite_eq_right (by omega : ¬ f i < b+1),ite_eq_left e] at z
    cases s <;> cases z
  have tail (i) (l : i < width u) : b+1 ≤ f (a+1+i) := by
    apply Nat.le_of_not_lt
    intro c
    obtain ⟨m,z⟩ := h.2 0 (a+1+i) (by omega) (by omega)
    rw [inv,length,ite_eq_right (by omega : ¬a+1+i < a+1),
      ite_eq_left (Nat.succ_pos _),inv,length,ite_eq_left c,slope (!s) m c] at z
    cases s <;> cases z
  refine ⟨?_,fun i => f (a+1+i) - (b+1),?_,?_⟩
  · have r := head a (by omega)
    have t := prior h a (by omega)
    omega
  · intro i l
    dsimp only
    have g := tail i l
    have q := h.1 (a+1+i) (by omega)
    omega
  intro i j l z
  obtain ⟨m,c⟩ := h.2 (a+1+i) (a+1+j) (by omega) (by omega)
  have g := tail i (by omega)
  have k := tail j z
  rw [inv,length,ite_eq_right (by omega : ¬a+1+j < a+1),
    ite_eq_right (by omega : ¬a+1+i < a+1),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
    inv,length,ite_eq_right (Nat.not_lt.mpr k),ite_eq_right (Nat.not_lt.mpr g)] at c
  exact ⟨by dsimp only;omega,c⟩

def layers : List Nat → Perm
  | [] => point
  | a::w => fork false (line true a) (layers w)

def code (j : Nat) (w : List Nat) := fork true (line false j) (layers w)

theorem reflect {x y} (h : Pattern (layers x) (layers y)) : Words.Fits x y := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => exact .nil
    | cons a x =>
      have c := short h
      rw [layers,layers,width,width,length] at c
      have p := positive (layers x)
      omega
  | cons b y ih =>
    cases x with
    | nil => exact Embeds.empty _
    | cons a x =>
      obtain ⟨f,e⟩ := h
      by_cases t : f 0 < b+1
      · obtain ⟨p,q⟩ := aligned (s:=false) (a:=a) (b:=b) (u:=layers x) (v:=layers y) e t
        exact .keep p (ih q)
      have z := intoRight (s:=false) (q:=line true b) (t:=layers y)
        (p:=layers (a::x)) e (by rw [length]; omega)
      exact .drop (ih ⟨_,z⟩)

theorem avoids {x i j k} (l : i < j) (m : j < k) (t : k < width (layers x))
    (e : inv (layers x) i j = false) : inv (layers x) i k = false := by
  induction x generalizing i j k with
  | nil => change k < 1 at t; omega
  | cons a x ih =>
    rw [layers,width,length] at t
    rw [layers,inv,length] at e ⊢
    by_cases r : j < a+1
    · rw [ite_eq_left r,slope true l r] at e
      cases e
    rw [ite_eq_right r] at e
    rw [ite_eq_right (by omega : ¬k < a+1)]
    by_cases p : i < a+1
    · rw [ite_eq_left p]
    rw [ite_eq_right p] at e ⊢
    exact ih (by omega) (by omega) (by omega) e

theorem forces {i j x y} (h : 0 < i) (p : Pattern (code i x) (code j y)) :
    i ≤ j ∧ Words.Fits x y := by
  obtain ⟨f,e⟩ := p
  by_cases t : f 0 < j+1
  · obtain ⟨l,r⟩ := aligned (s:=true) (a:=i) (b:=j) (u:=layers x) (v:=layers y) e t
    exact ⟨l,reflect r⟩
  have r := intoRight (s:=true) (q:=line false j) (t:=layers y)
    (p:=code i x) e (by rw [length]; omega)
  have len : i+1 < width (code i x) := by
    rw [code,width,length]; exact Nat.lt_add_of_pos_right (positive _)
  obtain ⟨l,b⟩ := r.2 0 1 (by decide) (by omega)
  obtain ⟨m,_⟩ := r.2 1 (i+1) (by omega) len
  have a := (r.2 0 (i+1) (by omega) len).2
  rw [code,inv,length,ite_eq_left (by omega : 1 < i+1),slope false (by decide : 0 < 1)
    (by omega : 1 < i+1)] at b
  rw [code,inv,length,ite_eq_right (Nat.lt_irrefl _),ite_eq_left (Nat.succ_pos _)] at a
  have z := avoids l m (r.1 _ len) b.symm
  exact False.elim (Bool.noConfusion (a.trans z))

end Orders

end
end TreeColors
