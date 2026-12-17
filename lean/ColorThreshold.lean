import ColorQuantile

/-! Threshold degree on bit streams. Multiplication by a single bit
and addition generate arbitrary finite sums of integer monomials. -/
namespace TreeColors
noncomputable section
namespace Threshold
open Query Scan

abbrev Form := Tape → Int
def gate (i : Nat) (p : Form) : Form := fun x => if x i then p x else 0
inductive Poly : Nat → Form → Prop
  | const {d} (c : Int) : Poly d (fun _ => c)
  | plus {d p q} : Poly d p → Poly d q → Poly d (fun x => p x + q x)
  | times {d p} (i : Nat) : Poly d p → Poly (d+1) (gate i p)

def sign (b : Bool) (z : Int) := if b then 0 < z else z < 0
def Realizes (f : Tape → Bool) (d : Nat) :=
  ∃ p, Poly d p ∧ ∀ x, sign (f x) (p x)
def Score (n : Nat) (b : Box) (d : Nat) :=
  Size n b ∧ ∃ f, Computes n b f ∧ Realizes f d ∧ ∀ e, Realizes f e → d ≤ e
def run (n : Nat) := peak (fun d => ∃ b, Score n b d)

end Threshold

def thirtySixthEntry := Threshold.run thirtyFifthEntry

namespace Threshold
open Query Scan

variable {p q : Form} {d e : Nat}

theorem Poly.step (h : Poly d p) : Poly (d+1) p := by
  induction h with
  | const c => exact .const c
  | plus _ _ l r => exact .plus l r
  | times i _ ih => exact .times i ih

theorem Poly.pad (h : Poly d p) (b : d ≤ e) : Poly e p := by
  induction b with
  | refl => exact h
  | step _ ih => exact ih.step

theorem Poly.neg (h : Poly d p) : Poly d (fun x => -p x) := by
  induction h with
  | const c => exact .const _
  | @plus _ f g _ _ l r =>
    rw [show (fun x => -(f x + g x)) = fun x => -f x + -g x from funext (fun x => by omega)]
    exact .plus l r
  | @times _ f i _ ih =>
    have a : (fun x => -gate i f x) = gate i (fun x => -f x) := by
      funext x;unfold gate; split <;> simp
    rw [a];exact .times i ih

def value (b : Bool) : Int := if b then 1 else -1

theorem represent (t : Query.Tree) : Poly (height t) (fun x => value (eval t x)) := by
  induction t with
  | leaf b => exact .const (value b)
  | ask i s t ih jh =>
    let v := fun x => value (eval t x) + -value (eval s x)
    have eq : (fun x => value (eval (.ask i s t) x)) =
        fun x => value (eval s x) + gate i v x := by
      funext x;rw [eval,gate];unfold v;split <;> omega
    rw [height,eq]
    have l := ih.pad (Nat.le_max_left _ (height t))
    exact .plus l.step (.times i (.plus (jh.pad (Nat.le_max_right ..)) l.neg))

theorem realize {f} (t : Query.Tree) (a : ∀ x, eval t x = f x) : Realizes f (height t) :=
  ⟨_,represent t,fun x => by rw [a];cases f x <;> simp [sign,value]⟩

theorem degree {n b f} (u : Size n b) (h : Computes n b f) :
    ∃ d, Score n b d := by
  obtain ⟨_,⟨t,r,rfl⟩,_⟩ := finiteDepth h
  obtain ⟨d,a,s⟩ := naturalsLeast _ ⟨_,realize t r⟩
  exact ⟨d,u,f,h,a,s⟩

theorem unique {n b d e} (g : Score n b d) (h : Score n b e) : d = e := by
  obtain ⟨_,f,⟨s,p,w⟩,l,m⟩ := g
  obtain ⟨_,f',⟨t,q,u⟩,v,r⟩ := h
  obtain rfl := Machine.unique p q
  have eq : f = f' := funext (fun x => uniqueWalk (w x) (u x))
  subst f'
  exact Nat.le_antisymm (m e v) (r d l)

theorem exactRun {n} (b : 2 ≤ n) : Peak (fun d => ∃ u, Score n u d) (run n) := by
  apply hasPeak (b:=Scan.best n)
  · rintro d ⟨u,l,f,c,_,y⟩
    obtain ⟨k,h⟩ := finiteDepth c
    have e := (exactBest b).2 k ⟨u,l,f,c,h⟩
    obtain ⟨t,r,rfl⟩ := h.1
    exact Nat.le_trans (y _ (realize t r)) e
  obtain ⟨u,l,_,c,_⟩ := (exactBest b).1
  obtain ⟨d,y⟩ := degree l c
  exact ⟨d,u,y⟩

def delta (i : Nat) (p : Form) : Form :=
  fun x => p (write i false x) - p (write i true x)

theorem Poly.fix (t : Poly d p) (i : Nat) (b) : Poly d (p ∘ write i b) := by
  induction t with
  | const z => exact .const z
  | plus _ _ a c => exact .plus a c
  | @times _ f j _ ih =>
    by_cases e : j = i
    · subst j
      cases b with
      | true =>
        have h : gate i f ∘ write i true = f ∘ write i true := by
          funext x;simp [gate,write]
        rw [h];exact ih.step
      | false =>
        have h : gate i f ∘ write i false = fun _ => 0 := by
          funext x;simp [gate,write]
        rw [h];exact .const 0
    have h : gate j f ∘ write i b = gate j (f ∘ write i b) := by
      funext x;simp [gate,write,e]
    rw [h];exact .times j ih

theorem Poly.flat (t : Poly d p) (h : d = 0) (x y) : p x = p y := by
  induction t with
  | const => rfl
  | plus _ _ a b => simp only [a h,b h]
  | times => omega

theorem Poly.drop (t : Poly d p) (i) : Poly (d-1) (delta i p) := by
  induction t with
  | const c =>
    have h : delta i (fun _ => c) = fun _ => 0 := by funext;simp [delta]
    rw [h];exact .const _
  | @plus _ f g _ _ a b =>
    have h : delta i (fun x => f x + g x) = fun x => delta i f x + delta i g x := by
      funext;simp only [delta];omega
    rw [h];exact .plus a b
  | @times d f j t ih =>
    by_cases e : j = i
    · subst j
      have h : delta i (gate i f) = fun x => -(f ∘ write i true) x := by
        funext;simp [delta,gate,write]
      rw [h];exact (t.fix i true).neg
    have h : delta i (gate j f) = gate j (delta i f) := by
      funext x
      cases b : x j <;> simp [delta,gate,write,b,e]
    rw [h]
    cases d with
    | zero =>
      have u : gate j (delta i f) = fun _ => 0 := by
        funext x;unfold gate delta;rw [t.flat rfl (write i false x) (write i true x)];simp
      rw [u];exact .const _
    | succ => exact .times j ih

end Threshold

end
end TreeColors
