import ColorTime

/-! Counting distinct reachable states of finitely branching systems. -/
namespace TreeColors
open Classical
noncomputable section
namespace Census
open Rewrite

variable {A : Type}

def Finite (R : A → A → Prop) := ∀ x, ∃ l : List A, ∀ y, R x y → y ∈ l
def Terminates (R : A → A → Prop) (x : A) := Acc (fun y x => R x y) x
def Seen (R : A → A → Prop) (x y : A) := ∃ k, Path R k x y
def Covers (R : A → A → Prop) (x : A) (s : List A) :=
  ∀ y, Seen R x y → y ∈ s
def count (R : A → A → Prop) (x : A) :=
  minimum (fun k => ∃ s, Covers R x s ∧ s.length = k)

variable {R : A → A → Prop} {x y : A}

theorem finite (f : Finite R) (h : Terminates R x) : ∃ s, Covers R x s := by
  induction h with
  | intro x _ ih =>
    obtain ⟨l,p⟩ := f x
    have g (y : A) : ∃ s, R x y → Covers R y s := by
      by_cases a : R x y
      · obtain ⟨s,v⟩ := ih y a
        exact ⟨s,fun _ => v⟩
      exact ⟨[],fun t => False.elim (a t)⟩
    refine ⟨x::l.flatMap (fun y => choose (g y)),?_⟩
    rintro z ⟨k,r⟩
    cases r with
    | stay => exact List.mem_cons_self
    | @via k _ y _ e w =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨y,p y e,choose_spec (g y) e z ⟨k,w⟩⟩)

theorem exactCount (f : Finite R) (h : Terminates R x) :
    (∃ l, Covers R x l ∧ l.length = count R x) ∧
      ∀ l, Covers R x l → count R x ≤ l.length := by
  obtain ⟨s,b⟩ := finite f h
  obtain ⟨a,d⟩ := minimumSpec (P:=fun k => ∃ l, Covers R x l ∧ l.length = k)
    ⟨_,s,b,rfl⟩
  exact ⟨a,fun l p => d _ ⟨l,p,rfl⟩⟩

theorem noCycle (h : Terminates R x) : ∀ y, R x y → ¬Seen R y x := by
  induction h with
  | intro x _ ih =>
    rintro y e ⟨k,t⟩
    cases t with
    | stay => exact ih _ e _ e ⟨0,.stay⟩
    | via r w => exact ih _ e _ r ⟨_,chain w (.via e .stay)⟩

theorem chainSize {k} (h : Terminates R x) (p : Path R k x y) (l)
    (c : Covers R x l) : k < l.length := by
  induction p generalizing l with
  | @stay x =>
    have t := c x ⟨0,.stay⟩
    exact List.length_pos_of_mem t
  | @via m x u v e _ ih =>
    have b : Covers R u (l.erase x) := by
      rintro y ⟨i,s⟩
      have d : y ≠ x := by
        rintro rfl
        exact noCycle h _ e ⟨i,s⟩
      exact (List.mem_erase_of_ne d).mpr (c y ⟨i+1,.via e s⟩)
    have g := ih (h.inv e) _ b
    rw [List.length_erase_of_mem (c x ⟨0,.stay⟩)] at g
    omega

theorem more {k} (f : Finite R) (h : Terminates R x) (p : Path R k x y) :
    k < count R x := by
  obtain ⟨l,t,e⟩ := (exactCount f h).1
  rw [← e]
  exact chainSize h p l t

end Census

end
end TreeColors
