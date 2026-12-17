import ColorRulers

namespace TreeColors
open Classical
noncomputable section
namespace Borels
open Blocks OpenSet

inductive Code : Event → Prop
  | basic {P} : openEvent P → Code P
  | neg {P} : Code P → Code (fun x => ¬ P x)
  | union {F : Nat → Event} : (∀ i, Code (F i)) → Code (fun x => ∃ i, F i x)

variable {U : Collection}

def join (a : Nat) (x : Rate) : Rate
  | 0 => a
  | i+1 => x i
def drop (k : Nat) (x : Rate) := fun i => x (k+i)
def cut (k : Nat) (x : Rate) (P : Event) : Event :=
  fun y => P (fun i => if i < k then x i else y (i-k))

theorem recover (k x P) : cut k x P (drop k x) = P x := by
  unfold cut
  congr 1
  funext i
  unfold drop
  split
  · rfl
  congr 1;omega

theorem start (x P) : cut 0 x P = P := by rfl

theorem next (k x P) : cut (k+1) x P = sectionAt (cut k x P) (x k) := by
  funext y
  change cut (k+1) x P y = cut k x P (join (x k) y)
  unfold cut
  congr 1
  funext i
  by_cases a : i < k
  · rw [ite_eq_left a,ite_eq_left (by omega : i < k+1)]
  by_cases b : i=k
  · subst i;simp [join]
  rw [ite_eq_right a,ite_eq_right (by omega : ¬i < k+1)]
  rw [show i-k = i-(k+1)+1 by omega]; rfl

theorem fix {k x y} (a : Agree k x y) (P) : cut k x P = cut k y P := by
  funext z
  unfold cut
  congr 1
  funext i
  split
  · exact a _ (by assumption)
  rfl

structure Rule (U : Collection) where
  menu : Nat → Rate → SetN
  wide : ∀ k x, U (menu k x)
  localAt : ∀ k x y, Agree k x y → menu k x = menu k y

def follows (s : Rule U) (x : Rate) := ∀ k, s.menu k x (x k)
def forces (U : Collection) (P : Event) :=
  ∃ s : Rule U, ∀ x, follows s x → P x

def idle (u : Ultra U) : Rule U where
  menu _ _ _ := True
  wide _ _ := u.all (fun _ => trivial)
  localAt _ _ _ _ := rfl

def guide (u : Ultra U) (P : Event) :=
  if a : forces U P then choose a else idle u

theorem wins (u : Ultra U) {P} (h : forces U P) {x} (a : follows (guide u P) x) :
    P x := by
  unfold guide at a
  rw [dite_eq_left h] at a
  exact choose_spec h _ a

theorem keep (u : Ultra U) (P : Event) (h : ¬forces U P) :
    U (fun a => ¬ forces U (sectionAt P a)) := by
  apply u.compl
  intro hit
  let s : Rule U := {
    menu := fun k x => match k with
      | 0 => fun a => forces U (sectionAt P a)
      | j+1 => (guide u (sectionAt P (x 0))).menu j (tail x)
    wide := by rintro (_|j) x;exact hit;exact Rule.wide _ _ _
    localAt := by
      rintro (_|j) x y e
      · rfl
      change (guide u (sectionAt P (x 0))).menu j (tail x) =
        (guide u (sectionAt P (y 0))).menu j (tail y)
      rw [e 0 (Nat.succ_pos _)]
      exact Rule.localAt _ _ _ _ (fun i a => e (i+1) (Nat.succ_lt_succ a)) }
  apply h
  refine ⟨s,fun x a => ?_⟩
  rw [← composePrefix P x]
  exact wins u (a 0 : forces U (sectionAt P (x 0))) (fun i => a (i+1))

def stay (u : Ultra U) (P : Event) : Rule U where
  menu k x a := ¬ forces U (cut k x P) → ¬ forces U (sectionAt (cut k x P) a)
  wide k x := by
    by_cases h : forces U (cut k x P)
    · exact u.all (fun _ v => False.elim (v h))
    exact u.up (keep u _ h) (fun _ v _ => v)
  localAt k x y h := by rw [fix h]

theorem avoid (u : Ultra U) {P x} (h : ¬ forces U P) (a : follows (stay u P) x)
    (k) : ¬ forces U (cut k x P) := by
  induction k with
  | zero => rwa [start]
  | succ k ih => rw [next];exact a k ih

def flip (P : Event) := fun x => ¬ P x
def many (F : Nat → Event) := fun x => ∃ i, F i x
def settled (U : Collection) (P : Event) := forces U P ∨ forces U (flip P)

theorem basic (u : Ultra U) {P} (v : openEvent P) : settled U P := by
  by_cases t : forces U P
  · exact Or.inl t
  refine Or.inr ⟨stay u P,?_⟩
  intro x a p
  obtain ⟨k,d⟩ := v _ p
  apply avoid u t a k
  exact ⟨idle u,fun y _ => d _ (fun _ h => (ite_eq_left h).symm)⟩

def demands (u : Ultra U) (F : Nat → Event) (k : Nat) (x : Rate) :=
  (List.range (k+1)).map fun j => (guide u (cut j x (flip (F j)))).menu (k-j) (drop j x)

def combine (u : Ultra U) (F : Nat → Event) : Rule U where
  menu k x := both ((stay u (many F)).menu k x) (Hit (demands u F k x))
  wide k x := by
    apply u.meet (Rule.wide _ _ _)
    apply u.hit
    intro p h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact Rule.wide _ _ _
  localAt k x y h := by
    rw [Rule.localAt _ _ _ _ h]
    suffices a : demands u F k x = demands u F k y by rw [a]
    apply List.map_inj_left.mpr
    intro j e
    have := List.mem_range.mp e
    rw [fix (show Agree j x y from fun i l => h i (by omega))]
    exact Rule.localAt _ _ _ _ (fun i l => h (j+i) (by omega))

theorem union (u : Ultra U) {F : Nat → Event}
    (d : ∀ j k x, settled U (cut k x (F j))) : settled U (many F) := by
  by_cases q : forces U (many F)
  · exact Or.inl q
  refine Or.inr ⟨combine u F,?_⟩
  rintro x a ⟨j,p⟩
  have e : ¬ forces U (cut j x (F j)) := by
    rintro ⟨s,t⟩
    exact avoid u q (fun i => (a i).1) j ⟨s,fun y h => ⟨j,t y h⟩⟩
  have z : forces U (cut j x (flip (F j))) := (d j j x).resolve_left e
  have r : follows (guide u (cut j x (flip (F j)))) (drop j x) := by
    intro i
    have g := (a (j+i)).2
    have b := g _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
    rw [Nat.add_sub_cancel_left] at b
    exact b
  have h := wins u z r
  rw [recover] at h
  exact h p

def preserves (f : Rate → Rate) := ∀ k x y, Agree k x y → Agree k (f x) (f y)

theorem allCodes (u : Ultra U) {P} (v : Code P) (f) (h : preserves f) :
    settled U (fun x => P (f x)) := by
  induction v generalizing f with
  | basic a =>
    apply basic u
    intro x w
    obtain ⟨k,b⟩ := a (f x) w
    exact ⟨k,fun y r => b _ (h _ _ _ r)⟩
  | neg _ ih =>
    rcases ih f h with q|q
    · obtain ⟨s,t⟩ := q
      exact Or.inr ⟨s,fun x a p => p (t x a)⟩
    exact Or.inl q
  | @union F _ ih =>
    apply union u (F:=fun j x => F j (f x))
    intro j k x
    apply ih j (fun y => f (fun i => if i < k then x i else y (i-k)))
    intro l y z a
    apply h
    intro i g
    dsimp only
    split
    · rfl
    exact a _ (by omega)

def offer (s : Rule U) := s.menu 0 id
def advance (s : Rule U) (a : Nat) : Rule U where
  menu k x := s.menu (k+1) (join a x)
  wide _ _ := s.wide _ _
  localAt k x y h := by
    apply s.localAt
    rintro (_|j) l
    · rfl
    exact h _ (by omega)

theorem respects {x s} (z : ∀ k, obey (offer (U:=U)) advance k s x) :
    follows s x := by
  intro k
  induction k generalizing s x with
  | zero =>
    rw [s.localAt 0 x id (by intro i a;omega)]
    exact (z 1).1
  | succ k ih =>
    have t := ih (x:=tail x) (s:=advance s (x 0)) (fun l => (z (l+1)).2)
    change s.menu (k+1) (join (x 0) (tail x)) (x (k+1)) at t
    rw [show join (x 0) (tail x) = x by funext i;cases i <;> rfl] at t
    exact t

theorem ramsey (tests : List Event) (h : ∀ P ∈ tests, Code P) :
    ∃ f, Increases f ∧ ∀ P ∈ tests, same P f := by
  obtain ⟨U,u,_⟩ := idempotent
  let plan (P : Event) := if forces U P then guide u P else guide u (flip P)
  obtain ⟨f,g,v⟩ := fusion u offer advance (fun a => a.wide _ _) (tests.map plan)
  refine ⟨f,g,?_⟩
  intro P p
  have good (x) (a : Increases x) : follows (plan P) (f ∘ x) :=
    respects (v x a _ (List.mem_map.mpr ⟨P,p,rfl⟩))
  have d : settled U P := allCodes u (h P p) id (fun _ _ _ a => a)
  intro x y a b
  have l := good x a
  have r := good y b
  unfold plan at l r
  by_cases z : forces U P
  · rw [ite_eq_left z] at l r
    exact ⟨fun _ => wins u z r,fun _ => wins u z l⟩
  rw [ite_eq_right z] at l r
  have w := d.resolve_left z
  exact ⟨fun m => False.elim (wins u w l m),fun m => False.elim (wins u w r m)⟩

end Borels

end
end TreeColors
