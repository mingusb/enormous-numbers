import ColorDiceWeights

namespace TreeColors
open Classical
noncomputable section
namespace Lamps

abbrev Word := List Nat
abbrev Point := Word × Nat
abbrev Site := Point × Bool
def inflate : Word → Word
  | [] => []
  | 0::l => 0::inflate l
  | (j+1)::l => (j+1)::j::inflate l

def up (f : Word → Word) : Point → Point
  | (w,0) => (f w,0)
  | (w,k+1) => if ∃ v, f v = w then (w,k+1) else (w,k)
def down (f : Word → Word) (p : Point) : Point :=
  if h : ∃ v, f v = p.1 then
    if p.2 = 0 then (choose h,0) else p
  else (p.1,p.2+1)

def origin : Point := ([],0)
def lamp (x : Point) : Site → Site := fun s =>
  (s.1,if s.1 = x then !s.2 else s.2)
def walk (f : Point → Point) : Site → Site := fun s => (f s.1,s.2)

def out (rigid : Bool) (i : Nat) : Point → Point :=
  if rigid then up (List.cons i) ∘ down inflate else up (List.cons i)
def back (rigid : Bool) (i : Nat) : Point → Point :=
  if rigid then up inflate ∘ down (List.cons i) else down (List.cons i)

inductive Key where
  | push (i : Nat)
  | pop (i : Nat)
  | tap

def act (b : Bool) : Key → Site → Site
  | .push i => walk (out b i)
  | .pop i => walk (back b i)
  | .tap => lamp origin

def play (b : Bool) : List Key → Site → Site
  | [] => id
  | k::l => play b l ∘ act b k

def reaches (b) (w) (k) :=
  ∃ l, l.length = k ∧ play b l = lamp (w,0)
def price (b w) := minimum (reaches b w)
def goal (n : Nat) := List.replicate (n+1) (n+1)
def expense (n) := price true (goal n)
end Lamps

def sixtySecondEntry := Lamps.expense sixtyFirstEntry

namespace Lamps

def oneToOne (f : Word → Word) := ∀ {v w}, f v = f w → v = w

theorem consInject (i : Nat) : oneToOne (List.cons i) :=
  fun e => (List.cons.inj e).2

theorem inject : oneToOne inflate := by
  intro v w
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact fun _ => rfl
    | cons i w => cases i <;> simp [inflate]
  | cons i v ih =>
    cases w with
    | nil => cases i <;> simp [inflate]
    | cons j w =>
      cases i <;> cases j <;> simp [inflate] <;> grind

theorem undo {f} (h : oneToOne f) (p : Point) : down f (up f p) = p := by
  obtain ⟨w,k⟩ := p
  cases k with
  | zero =>
    have g : ∃ v, f v = f w := ⟨w,rfl⟩
    simp only [up,down,dite_eq_left g,ite_true]
    rw [h (choose_spec g)]
  | succ k =>
    by_cases g : ∃ v, f v = w
    · simp [up,down,g]
    simp [up,down,g]

theorem redo (f) (p : Point) : up f (down f p) = p := by
  obtain ⟨w,k⟩ := p
  by_cases g : ∃ v, f v = w
  · cases k with
    | zero => simp [up,down,g,choose_spec g]
    | succ k => simp [up,down,g]
  simp [up,down,g]

theorem cancel (b i x) : back b i (out b i x) = x := by
  cases b <;> simp [back,out,undo (consInject i),redo]

theorem restore (b i x) : out b i (back b i x) = x := by
  cases b <;> simp [back,out,undo inject,redo]

def next (b : Bool) (w : Word) := if b then inflate w else w
def measures (b : Bool) (c : Word → Nat) :=
  c [] = 0 ∧ ∀ i w, c (i::w) = c (next b w) + 1

theorem front (b i w) : back b i (i::w,0) = (next b w,0) := by
  have q : down (List.cons i) (i::w,0) = (w,0) := undo (consInject i) (w,0)
  cases b <;> simp [back,q,next,up]

theorem append (b l r s) : play b (l++r) s = play b r (play b l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

theorem wrap {b w k} (h : reaches b (next b w) k) (i) : reaches b (i::w) (k+2) := by
  obtain ⟨l,p,e⟩ := h
  refine ⟨.pop i :: (l++[.push i]),by simp [p],?_⟩
  funext s
  obtain ⟨x,t⟩ := s
  rw [play,Function.comp_apply,append,e]
  have u : back b i x = (next b w,0) ↔ x = (i::w,0) := by
    rw [← front b i w]
    exact ⟨fun q => by simpa [restore] using congrArg (out b i) q,congrArg _⟩
  simp [act,play,walk,lamp,restore,u]

variable {b : Bool} {c : Word → Nat}
theorem attain (h : measures b c) (w) : reaches b w (2*c w+1) := by
  generalize e : c w = m
  induction m using Nat.strongRecOn generalizing w with
  | ind m ih =>
    cases w with
    | nil =>
      rw [h.1] at e
      exact ⟨[.tap],by simp; omega,rfl⟩
    | cons i w =>
      rw [h.2] at e
      have a := wrap (w:=w) (ih (c (next b w)) (by omega) _ rfl) i
      rwa [show 2*m+1=2*c (next b w)+1+2 by omega]

def near (x y : Nat) := x ≤ y+1 ∧ y ≤ x+1
theorem forward (h : measures b c) (x : Point) (i) :
    near (c x.1) (c (out b i x).1) := by
  obtain ⟨w,k⟩ := x
  cases b with
  | false =>
    cases k with
    | zero => simp [near,out,up,h.2,next]; omega
    | succ k =>
      simp [out,up]
      split <;> simp [near]
  | true =>
    by_cases v : ∃ y, inflate y = w
    · cases k with
      | zero =>
        have t := h.2 i (choose v)
        simp [next,choose_spec v] at t
        simp [out,up,down,v,near,t]; omega
      | succ k =>
        simp [out,up,down,v]
        split <;> simp [near]
    simp [out,up,down,v]
    split <;> simp [near]

def height (c : Word → Nat) (s : Site) := c s.1.1

theorem unitCost (h : measures b c) (k : Key) (x : Site) :
    near (height c x) (height c (act b k x)) ∧
    (x.2 ≠ (act b k x).2 → height c x = 0 ∧ height c (act b k x) = 0) := by
  cases k with
  | push i => exact ⟨forward h x.1 i,fun e => absurd rfl e⟩
  | pop i =>
    have u := forward h (back b i x.1) i
    rw [restore] at u
    exact ⟨⟨u.2,u.1⟩,fun e => absurd rfl e⟩
  | tap =>
    by_cases e : x.1 = origin
    · simp [act,lamp,height,e,origin,h.1,near]
    simp [act,lamp,height,e,near]

theorem trip (h : measures b c) (l) (x) :
    height c (play b l x) ≤ height c x + l.length ∧
    (x.2 ≠ (play b l x).2 → height c x + height c (play b l x) + 1 ≤ l.length) := by
  induction l generalizing x with
  | nil => simp [play]
  | cons k l ih =>
    specialize ih (act b k x)
    rw [play,Function.comp_apply,List.length_cons]
    obtain ⟨⟨u,v⟩,p⟩ := unitCost h k x
    refine ⟨by omega,fun d => ?_⟩
    by_cases e : x.2 = (act b k x).2
    · have g := ih.2 (e ▸ d)
      omega
    have g := p e
    omega

theorem optimal (h : measures b c) (w) : price b w = 2*c w+1 := by
  obtain ⟨⟨l,p,e⟩,t⟩ := minimumSpec (P:=reaches b w) ⟨_,attain h w⟩
  apply Nat.le_antisymm (t _ (attain h w))
  have r := (trip h l ((w,0),false)).2
  rw [e] at r
  simp [lamp,height] at r
  omega

theorem plain (n) : price false (goal n) = 2*(n+1)+1 := by
  have h : measures false List.length := ⟨rfl,fun _ _ => rfl⟩
  simp [optimal h,goal]

end Lamps

end
end TreeColors
