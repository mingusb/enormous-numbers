import ColorRigidity

namespace TreeColors
open Classical
noncomputable section
namespace Plans

abbrev Rel (X : Type) := X → X → Prop
def tag {X} (R : Rel X) : Rel (Bool × X) :=
  fun a b => a.1 = b.1 ∧ R a.2 b.2

def answer {X} (u : Bool) (R : Rel X) : Rel (List X) :=
  if u then fun a b => ∀ y ∈ b, ∃ x ∈ a, R x y
  else fun a b => ∀ x ∈ a, ∃ y ∈ b, R x y

def Plan : Nat → Type
  | 0 => Nat
  | d+1 => List (Bool × Plan d)

def matchesAt : (d : Nat) → Bool → Rel (Plan d)
  | 0,_ => fun a b : Nat => a ≤ b
  | d+1,u => answer u (tag (matchesAt d (!u)))

def allowed : (d : Nat) → Nat → Plan d → Prop
  | 0,t => fun x : Nat => x ≤ t
  | d+1,t => fun l : List (Bool × Plan d) =>
      l ≠ [] ∧ l.length ≤ t ∧ ∀ a ∈ l, allowed d t a.2

def run (n) := record (matchesAt (n+1) true) (fun i => allowed (n+1) (n+i))

end Plans

def fiftySecondEntry := Plans.run fiftyFirstEntry

namespace Plans
open Ramsey

def drop (s : Rate) := fun i => s (i+1)
def localAt {X} (k : Nat) (A : Rate → X) :=
  ∀ s t, Agree k s t → A s = A t
def Arrays {X} (R : Rel X) :=
  ∀ k (A : Rate → X), localAt k A → ∃ s, Increases s ∧ R (A s) (A (drop s))

theorem inevitable {X} {R : Rel X} (h : Arrays R) : Inevitable R := by
  intro x
  obtain ⟨s,a,g⟩ := h 1 (fun y => x (y 0))
    (fun _ _ e => congrArg x (e 0 (by decide)))
  exact ⟨_,_,a (by decide : 0 < 1),g⟩

theorem naturals : Arrays (fun x y : Nat => x ≤ y) := by
  intro k A _
  apply Classical.byContradiction
  intro bad
  let b := fun i : Nat => A (fun j => j+i)
  have z (i) : b (i+1) < b i := by
    apply Nat.lt_of_not_ge
    intro u
    have t : drop (fun j => j+i) = fun j => j+(i+1) := by
      funext; dsimp only [drop];omega
    exact bad ⟨fun j => j+i,fun _ _ g => Nat.add_lt_add_right g _,by rw [t];exact u⟩
  have e (i) : b i + i ≤ b 0 := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => have := z i;omega
  have := e (b 0+1)
  omega

variable {X : Type} {R : Rel X}
theorem tagged (h : Arrays R) : Arrays (tag R) := by
  intro k A e
  let C : Ramsey.Paint := fun w => (A (fun i => w.getD i 0)).1.toNat
  have b (w) : C w < 2 := by unfold C;cases (A _).1 <;> decide
  obtain ⟨f,a,c,g⟩ := infinite k 2 C b
  have paint (s) (u : Increases s) : (A (f ∘ s)).1.toNat = c := by
    have t := g s u
    unfold C at t
    rwa [e _ (f ∘ s) (fun i l => KeySet.atIndex _ l)] at t
  obtain ⟨s,u,v⟩ := h k (fun z => (A (f ∘ z)).2) (fun x y d => congrArg Prod.snd
    (e _ _ (fun i l => congrArg f (d i l))))
  have t := (paint _ u).trans (paint (drop s)
    (fun _ _ l => u (Nat.succ_lt_succ l))).symm
  refine ⟨f ∘ s,compose a u,?_,v⟩
  have z (b c : Bool) (x : b.toNat=c.toNat) : b=c := by cases b <;> cases c <;> simp_all
  exact z _ _ t

def missing (u : Bool) (R : Rel X) (l m : List X) (z : X) :=
  if u then z ∈ m ∧ ∀ a ∈ l, ¬ R a z else z ∈ l ∧ ∀ b ∈ m, ¬ R z b

theorem point [Inhabited X] (u : Bool) (R : Rel X) (l m) :
    ∃ z, ¬ answer u R l m → missing u R l m z := by
  by_cases e : answer u R l m
  · exact ⟨default,fun d => False.elim (d e)⟩
  cases u
  · simp only [answer,Bool.false_eq_true,ite_false] at e
    obtain ⟨x,v⟩ := Classical.not_forall.mp e
    exact ⟨x,fun _ => ⟨Classical.byContradiction (fun n => v (fun t => False.elim (n t))),
      fun b p g => v (fun _ => ⟨b,p,g⟩)⟩⟩
  simp only [answer,ite_true] at e
  obtain ⟨y,v⟩ := Classical.not_forall.mp e
  exact ⟨y,fun _ => ⟨Classical.byContradiction (fun n => v (fun t => False.elim (n t))),
    fun a p g => v (fun _ => ⟨a,p,g⟩)⟩⟩

theorem lift [Inhabited X] (h : Arrays R) (u) : Arrays (answer u R) := by
  intro k A e
  apply Classical.byContradiction
  intro bad
  let pick := fun l m => choose (point u R l m)
  let B := fun s => pick (A s) (A (drop s))
  have miss (s) (a : Increases s) : missing u R (A s) (A (drop s)) (B s) :=
    choose_spec (point u R _ _) (fun v => bad ⟨s,a,v⟩)
  have t : localAt (k+1) B := by
    intro s v q
    have f : Agree k (drop s) (drop v) := fun i p => q _ (Nat.succ_lt_succ p)
    unfold B
    rw [e _ _ f,e s v (fun i r => q i (by omega))]
  obtain ⟨s,a,o⟩ := h _ _ t
  have x := miss s a
  have y := miss (drop s) (fun _ _ w => a (Nat.succ_lt_succ w))
  cases u with
  | false => exact x.2 _ y.1 o
  | true => exact y.2 _ x.1 o

@[instance_reducible] def inhabitedPlan : (d : Nat) → Inhabited (Plan d)
  | 0 => ⟨(0 : Nat)⟩
  | _+1 => ⟨[]⟩

theorem arrays (d u) : Arrays (matchesAt d u) := by
  induction d generalizing u with
  | zero => exact naturals
  | succ d ih =>
    letI := inhabitedPlan d
    exact lift (tagged (ih (!u))) u

theorem choices (d t) : ∃ L : List (Plan d), ∀ p, allowed d t p → p ∈ L := by
  induction d with
  | zero => exact ⟨List.range (t+1),fun _ h => List.mem_range.mpr (Nat.lt_succ_of_le h)⟩
  | succ d ih =>
    obtain ⟨A,e⟩ := ih
    let B := A.map (Prod.mk false) ++ A.map (Prod.mk true)
    refine ⟨words B t,fun p h => wordsMem h.2.1 ?_⟩
    rintro ⟨_|_,y⟩ b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,e _ (h.2.2 _ b),rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,e _ (h.2.2 _ b),rfl⟩)

theorem optimum (n) :
    Peak (fun k => ∃ x, Avoid (matchesAt (n+1) true)
      (fun i => allowed (n+1) (n+i)) k x) (run n) := by
  letI := inhabitedPlan (n+1)
  exact recordExact (inevitable (arrays _ _)) (fun _ => choices _ _)

end Plans

end
end TreeColors
