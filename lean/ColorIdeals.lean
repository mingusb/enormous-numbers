import ColorRare

/-! Polynomials over the two-element field. A coefficient function
is a polynomial when its support is finite. Ideal membership is the
closure under binary sums and arbitrary monomial multiples. -/
namespace TreeColors
open Classical
noncomputable section
namespace Ideals
open Vectors

abbrev Poly (d : Nat) := Vec d → Bool
variable {d : Nat}

def add (p q : Poly d) : Poly d := fun u => xor (p u) (q u)
def plus (a b : Vec d) : Vec d := fun i => a i + b i
def gap (b a : Vec d) : Vec d := fun i => b i - a i
def shift (a : Vec d) (p : Poly d) : Poly d :=
  fun u => if Fits a u then p (gap u a) else false

inductive Span (G : Poly d → Prop) : Poly d → Prop
  | nil : Span G (fun _ => false)
  | gen {p} : G p → Span G p
  | sum {p q} : Span G p → Span G q → Span G (add p q)
  | mul {p} (a : Vec d) : Span G p → Span G (shift a p)

def Small (b : Nat) (p : Poly d) := ∀ u, p u = true → Box b u
def Past (f : Nat → Poly d) (i : Nat) (p : Poly d) := ∃ j < i, f j = p
def Chain (d n k : Nat) (f : Nat → Poly d) :=
  ∀ i, i < k → Small (n+i) (f i) ∧ ¬Span (Past f i) (f i)
def run (d n : Nat) := peak (fun k => ∃ f, Chain d n k f)

end Ideals

def twentiethEntry := Ideals.run nineteenthEntry nineteenthEntry

namespace Ideals
open Vectors

variable {d : Nat} {x y z : Vec d} {p q : Poly d}

def Before (x y : Vec d) :=
  ∃ i, x i < y i ∧ ∀ j, i.val < j.val → x j = y j

theorem trans (a : Before x y) (b : Before y z) : Before x z := by
  obtain ⟨i,s,u⟩ := a
  obtain ⟨j,t,v⟩ := b
  by_cases e : i.val = j.val
  · obtain rfl := Fin.ext e
    exact ⟨i,Nat.lt_trans s t,fun k l => (u k l).trans (v k l)⟩
  by_cases w : i.val < j.val
  · exact ⟨j,by rw [u _ w]; exact t,fun k l => (u k (by omega)).trans (v k l)⟩
  exact ⟨i,by rw [← v i (by omega)]; exact s,fun k l => (u k l).trans (v k (by omega))⟩

theorem trichotomy (x y : Vec d) : x = y ∨ Before x y ∨ Before y x := by
  by_cases t : x = y
  · exact .inl t
  let P := fun i => ∃ h : i < d, x ⟨i,h⟩ ≠ y ⟨i,h⟩
  have u : ∃ i, P i := by
    obtain ⟨i,a⟩ := Classical.not_forall.mp (fun h => t (funext h))
    exact ⟨_,i.isLt,a⟩
  obtain ⟨⟨h,e⟩,v⟩ := hasPeak (P:=P) (b:=d) (fun i ⟨g,_⟩ => Nat.le_of_lt g) u
  let i : Fin d := ⟨peak P,h⟩
  have z (j : Fin d) (l : i.val < j.val) : x j = y j :=
    Classical.byContradiction (fun a => Nat.not_le_of_lt l (v _ ⟨j.isLt,a⟩))
  change x i ≠ y i at e
  by_cases k : x i < y i
  · exact .inr (.inl ⟨i,k,z⟩)
  exact .inr (.inr ⟨i,by omega,fun j l => (z j l).symm⟩)

def coords (x : Vec d) : Rate := fun i => if h : i < d then x ⟨i,h⟩ else 0

theorem well (d : Nat) : WellFounded (@Before d) := by
  have map {x y : Vec d} (h : Before x y) : Reactor.Lower d (coords x) (coords y) := by
    obtain ⟨i,l,e⟩ := h
    refine ⟨i.val,i.isLt,by simpa [coords] using l,?_⟩
    intro j t u
    simp [coords,u,e ⟨j,u⟩ t]
  have key (v) (a : Acc (Reactor.Lower d) v) : ∀ x : Vec d, coords x = v → Acc Before x := by
    induction a with
    | intro v _ ih =>
      rintro x rfl
      exact .intro _ fun y g => ih _ (map g) y rfl
  exact ⟨fun x => key _ ((Reactor.well d).apply _) x rfl⟩

def Lead (p : Poly d) (x : Vec d) :=
  p x = true ∧ ∀ z, p z = true → z = x ∨ Before z x
def Bounded (p : Poly d) := ∃ b, Small b p

theorem leadList (l : List (Vec d)) (p : Poly d) :
    (∀ x ∈ l, p x = false) ∨
      ∃ x, p x = true ∧ ∀ z ∈ l, p z = true → z = x ∨ Before z x := by
  induction l with
  | nil => exact .inl (by simp)
  | cons a l ih =>
    cases e : p a with
    | false =>
      rcases ih with t|⟨x,h,t⟩
      · exact .inl (by simp [e]; exact t)
      right
      refine ⟨x,h,?_⟩
      intro z m g
      rcases List.mem_cons.mp m with rfl|w
      · simp [e] at g
      exact t _ w g
    | true =>
      right
      rcases ih with t|⟨x,h,t⟩
      · refine ⟨a,e,?_⟩
        intro z m g
        rcases List.mem_cons.mp m with rfl|w
        · exact .inl rfl
        simp [t _ w] at g
      by_cases u : a = x ∨ Before a x
      · refine ⟨x,h,?_⟩
        intro z m g
        rcases List.mem_cons.mp m with rfl|w
        · exact u
        exact t _ w g
      have r := (trichotomy a x).resolve_left (fun v => u (.inl v))
      have b := r.resolve_left (fun v => u (.inr v))
      refine ⟨a,e,?_⟩
      intro z m g
      rcases List.mem_cons.mp m with rfl|w
      · exact .inl rfl
      rcases t _ w g with rfl|l
      · exact .inr b
      exact .inr (trans l b)

theorem leading {G} (r : Bounded p) (h : ¬ Span G p) : ∃ x, Lead p x := by
  obtain ⟨b,u⟩ := r
  obtain ⟨V,e⟩ := boxes d b
  rcases leadList V p with t|⟨x,g,t⟩
  · have eq : p = fun _ => false := by
      funext v
      cases z : p v with
      | false => rfl
      | true => exact (z.symm.trans (t v (e v (u v z))))
    exact False.elim (h (eq.symm ▸ Span.nil))
  exact ⟨x,g,fun z v => t z (e z (u z v)) v⟩

theorem shifted {a : Vec d} (h : Lead p x) : Lead (shift a p) (plus a x) := by
  constructor
  · have w : Fits a (plus a x) := fun i => Nat.le_add_right _ _
    have eq : gap (plus a x) a = x := funext (fun _ => Nat.add_sub_cancel_left ..)
    rw [shift,ite_eq_left w,eq,h.1]
  intro z e
  unfold shift at e
  split at e
  next u =>
    rcases h.2 _ e with q|⟨i,l,v⟩
    · left
      funext j
      have r := congrFun q j
      have := u j
      unfold gap at r
      unfold plus
      omega
    right
    refine ⟨i,?_,?_⟩
    · unfold gap at l
      unfold plus
      omega
    intro j t
    have g := v _ t
    have := u j
    unfold gap at g
    unfold plus
    omega
  contradiction

theorem support (h : add p q x = true) : p x = true ∨ q x = true := by
  unfold add at h
  cases e : p x <;> cases v : q x <;> simp_all

theorem cancel (a : Lead p x) (b : Lead q x) (g : Lead (add p q) y) : Before y x := by
  have h : y ≠ x := by
    rintro rfl
    have t := g.1
    rw [add,a.1,b.1] at t
    contradiction
  rcases support g.1 with v|v
  · exact (a.2 _ v).resolve_left h
  exact (b.2 _ v).resolve_left h

theorem boundVec (a : Vec d) : ∃ b, Box b a := by
  obtain ⟨b,h⟩ := Machine.boundOn (List.finRange d) (fun i j => a i = j)
    (fun _ _ _ p q => p.symm.trans q)
  exact ⟨b,fun i => h i (List.mem_finRange i) _ rfl⟩

theorem finiteSpan {G} (h : ∀ p, G p → Bounded p) (t : Span G p) : Bounded p := by
  induction t with
  | nil => exact ⟨0,fun _ e => by contradiction⟩
  | gen b => exact h _ b
  | sum _ _ l r =>
    obtain ⟨a,x⟩ := l
    obtain ⟨b,y⟩ := r
    refine ⟨a+b,?_⟩
    intro z e i
    rcases support e with g|g
    · exact Nat.le_trans (x z g i) (Nat.le_add_right ..)
    exact Nat.le_trans (y z g i) (Nat.le_add_left ..)
  | mul a _ u =>
    obtain ⟨t,k⟩ := boundVec a
    obtain ⟨b,l⟩ := u
    refine ⟨b+t,?_⟩
    intro z e i
    unfold shift at e
    split at e
    · have y := l _ e i
      have := k i
      unfold gap at y
      omega
    contradiction

theorem liftSpan {G H} (s : ∀ p, G p → H p) (t : Span G p) : Span H p := by
  induction t with
  | nil => exact .nil
  | gen h => exact .gen (s _ h)
  | sum _ _ a b => exact .sum a b
  | mul v _ a => exact .mul v a

theorem recover {G} (g : Span G (add p q)) (t : Span G q) : Span G p := by
  have e : add (add p q) q = p := by
    funext x
    unfold add
    cases p x <;> cases q x <;> rfl
  exact e ▸ Span.sum g t

end Ideals

end
end TreeColors
