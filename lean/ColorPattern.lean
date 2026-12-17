import ColorSchedule

/-! Pattern containment for separable permutations. A fork places
the left block first in position order, and either below (false) or
above (true) the right block in value order. -/
namespace TreeColors
open Classical
noncomputable section
namespace Orders

inductive Perm
  | point
  | fork (down : Bool) (u v : Perm)
  deriving Inhabited
open Perm

def width : Perm → Nat
  | point => 1
  | fork _ u v => width u + width v

/-- For i < j, does the earlier position have the higher value? -/
def inv : Perm → Nat → Nat → Bool
  | point, _, _ => false
  | fork s u v, i, j =>
    if j < width u then inv u i j
    else if i < width u then s
    else inv v (i-width u) (j-width u)

def Witness (p q : Perm) (f : Rate) :=
  (∀ i, i < width p → f i < width q) ∧
    ∀ i j, i < j → j < width p →
      f i < f j ∧ inv p i j = inv q (f i) (f j)

def Pattern (p q : Perm) := ∃ f, Witness p q f
def Small (t : Nat) (p : Perm) := width p ≤ (t+2)^2
def run (n : Nat) := record Pattern (fun i => Small (n+i))

end Orders

def twentySixthEntry := Orders.run twentyFifthEntry

namespace Orders
open Perm

theorem positive (x : Perm) : 0 < width x := by
  induction x with
  | point => exact Nat.zero_lt_one
  | fork _ a b ih jh => rw [width]; omega

theorem prior {p q f} (h : Witness p q f) (i : Nat) (e : i < width p) : i ≤ f i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt (ih (by omega)) (h.2 _ _ (Nat.lt_succ_self i) e).1

theorem short {p q} (h : Pattern p q) : width p ≤ width q := by
  obtain ⟨f,t⟩ := h
  have u := positive p
  have e : width p - 1 < width p := by omega
  have c := prior t _ e
  have d := t.1 _ e
  omega

theorem self (p) : Pattern p p := ⟨id,fun _ h => h,fun _ _ l _ => ⟨l,rfl⟩⟩

theorem left {a b} (h : Pattern a b) (s c) : Pattern a (fork s b c) := by
  obtain ⟨f,bound,e⟩ := h
  refine ⟨f,fun i l => Nat.lt_of_lt_of_le (bound i l) (Nat.le_add_right ..),?_⟩
  intro i j l t
  rw [inv,ite_eq_left (bound j t)]
  exact e _ _ l t

theorem right {a c} (h : Pattern a c) (s b) : Pattern a (fork s b c) := by
  obtain ⟨f,bound,e⟩ := h
  refine ⟨fun i => width b + f i,fun i l => Nat.add_lt_add_left (bound i l) _,?_⟩
  intro i j l t
  obtain ⟨u,v⟩ := e i j l t
  simp only [inv,ite_eq_right (by omega : ¬ width b + f j < width b),
    ite_eq_right (by omega : ¬ width b + f i < width b),Nat.add_sub_cancel_left]
  exact ⟨Nat.add_lt_add_left u _,v⟩

theorem both {a b x y} (h : Pattern a x) (g : Pattern b y) (s) :
    Pattern (fork s a b) (fork s x y) := by
  obtain ⟨f,t,u⟩ := h
  obtain ⟨k,r,e⟩ := g
  let v := fun i => if i < width a then f i else width x+k (i-width a)
  refine ⟨v,?_,?_⟩
  · intro i l
    rw [width] at l ⊢
    unfold v
    split
    · exact Nat.lt_of_lt_of_le (t i (by omega)) (Nat.le_add_right ..)
    exact Nat.add_lt_add_left (r _ (by omega)) _
  intro i j l p
  rw [width] at p
  by_cases w : j < width a
  · have z : i < width a := by omega
    simp only [v,ite_eq_left w,ite_eq_left z,inv,ite_eq_left (t j w)]
    exact u i j l w
  have mid : ¬ width x + k (j-width a) < width x := by omega
  by_cases d : i < width a
  · have m := t i d
    simp only [v,ite_eq_right w,ite_eq_left d,inv,ite_eq_right mid,ite_eq_left m]
    exact ⟨by omega,trivial⟩
  have low : ¬ width x + k (i-width a) < width x := by omega
  simp only [v,ite_eq_right w,ite_eq_right d,inv,ite_eq_right mid,ite_eq_right low,
    Nat.add_sub_cancel_left]
  obtain ⟨c,z⟩ := e (i-width a) (j-width a) (by omega) (by omega)
  exact ⟨Nat.add_lt_add_left c _,z⟩

inductive Sub : Perm → Perm → Prop
  | l (a b s) : Sub a (fork s a b)
  | r (a b s) : Sub b (fork s a b)

theorem smallChild {a b} (e : Sub a b) : width a < width b := by
  cases e with
  | l a b _ => exact Nat.lt_add_of_pos_right (positive b)
  | r a b _ => exact Nat.lt_add_of_pos_left (positive a)

theorem ordered : Inevitable Pattern := by
  apply inevitableMinimal width
  intro x b
  have s : Inevitable (fun p q : Under Sub x => Pattern p.val q.val) := by
    apply childrenGood b smallChild
    intro a c d p e
    cases e with
    | l => exact left p _ _
    | r => exact right p _ _
  have node (i) : ∃ u v : Under Sub x, ∃ t, x i = fork t u.val v.val := by
    cases e : x i with
    | point =>
      apply False.elim
      apply b.1 i (i+1) (Nat.lt_succ_self _)
      rw [e]
      exact ⟨fun _ => 0,fun _ _ => positive _,fun i j _ p => by change j < 1 at p;omega⟩
    | fork t a c => exact ⟨⟨a,i,e.symm ▸ Sub.l a c t⟩,⟨c,i,e.symm ▸ Sub.r a c t⟩,t,rfl⟩
  let u := fun i => choose (node i)
  let v := fun i => choose (choose_spec (node i))
  let t := fun i => choose (choose_spec (choose_spec (node i)))
  have e (i) : x i = fork (t i) (u i).val (v i).val :=
    choose_spec (choose_spec (choose_spec (node i)))
  obtain ⟨f,inc,fg⟩ := goodPart s u
  obtain ⟨g,jmp,gg⟩ := goodPart s (fun i => v (f i))
  obtain ⟨p,l,_,r⟩ := Ramsey.infiniteFiber (d:=2)
    (fun i => (t (f (g i))).toNat) (fun i => by cases t (f (g i)) <;> decide)
  have same : t (f (g (p 0))) = t (f (g (p 1))) := by
    have c := (r 0).trans (r 1).symm
    cases h : t (f (g (p 0))) <;> cases k : t (f (g (p 1))) <;>
      simp [h,k,Bool.toNat] at c ⊢
  have d := l (Nat.lt_succ_self 0)
  apply b.1 _ _ (inc (jmp d))
  rw [e,e (f (g (p 1))),same]
  exact both (fg (jmp d)) (gg d) _

def pool : Nat → List Perm
  | 0 => []
  | t+1 => point :: [false,true].flatMap (fun s =>
      (pool t).flatMap (fun a => (pool t).map (fork s a)))

theorem generated {x t} (e : width x ≤ t) : x ∈ pool t := by
  induction t generalizing x with
  | zero => exact False.elim (Nat.not_le_of_lt (positive _) e)
  | succ t ih =>
    rw [pool]
    cases x with
    | point => exact List.mem_cons_self
    | fork s a b =>
      have u := positive a
      have v := positive b
      rw [width] at e
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨s,by cases s <;> simp,List.mem_flatMap.mpr
        ⟨a,ih (by omega),List.mem_map.mpr ⟨b,ih (by omega),rfl⟩⟩⟩

theorem exactRun (n : Nat) :
    Peak (fun k => ∃ x, Avoid Pattern (fun i => Small (n+i)) k x) (run n) :=
  recordExact ordered (fun i => ⟨pool ((n+i+2)^2),fun _ h => generated h⟩)

end Orders

end
end TreeColors
