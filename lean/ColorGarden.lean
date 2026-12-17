import ColorWords
import ColorBlocks

/-! Finite labelled plane trees. Within a tree one may pass down to a
subtree. At matched roots compare labels and retain children in order. -/
namespace TreeColors
open Classical
noncomputable section
namespace Garden

inductive Plant where
  | root (label : Nat) (children : List Plant)
deriving Inhabited

open Plant

inductive Fits : Plant → Plant → Prop
  | dive {a b u v} : b ∈ v → Fits a b → Fits a (root u v)
  | meet {a b u v} : a ≤ b → Embeds Fits u v → Fits (root a u) (root b v)

def pool (budget : Nat) : Nat → List Plant
  | 0 => []
  | h+1 => (List.range (budget+1)).flatMap (fun a =>
      (words (pool budget h) budget).map (root a))

def Allowed (k : Nat) (x : Plant) := x ∈ pool k k

def run (n : Nat) := record Fits (fun i => Allowed (n+i))

end Garden

def sixthEntry := Garden.run fifthEntry

namespace Garden
open Plant

def Child (s t : Plant) := s ∈ (match t with | root _ v => v)

theorem proper {s t} (h : Child s t) : sizeOf s < sizeOf t := by
  cases t with
  | root b v =>
    change s ∈ v at h
    have l := List.sizeOf_lt_of_mem h
    simp only [Plant.root.sizeOf_spec]
    omega

theorem unpackList {A : Type} {Q : A → A → Prop} (f : A → Plant)
    (liftQ : ∀ a b, Q a b → Fits (f a) (f b)) {l m : List A}
    (e : Embeds Q l m) : Embeds Fits (l.map f) (m.map f) := by
  induction e with
  | nil => exact .nil
  | drop _ ih => exact .drop ih
  | keep p _ ih => exact .keep (liftQ _ _ p) ih

/-- Ordered, labelled version of the tree theorem. -/
theorem kruskal : Inevitable Fits := by
  apply inevitableMinimal sizeOf
  intro x b
  let A := {s // ∃ i, Child s (x i)}
  let Q := fun a c : A => Fits a.val c.val
  have ch : Inevitable Q := by
    apply childrenGood b proper
    intro a c d p e
    cases d with
    | root _ _ => exact .dive e p
  have rep (i : Nat) : ∃ a : Nat, ∃ l : List A, x i = root a (l.map Subtype.val) := by
    cases e : x i with
    | root a v =>
      have lift (s : Plant) (h : s ∈ v) : ∃ j, Child s (x j) := ⟨i,by rw [e]; exact h⟩
      refine ⟨a,v.attach.map (fun s => (⟨s.val,lift _ s.property⟩ : A)),?_⟩
      rw [List.map_map]
      change root a v = root a (v.attach.map Subtype.val)
      simp
  let a := fun i => choose (rep i)
  let l := fun i => choose (choose_spec (rep i))
  have e (i) : x i = root (a i) ((l i).map Subtype.val) :=
    choose_spec (choose_spec (rep i))
  obtain ⟨f,inc,ok⟩ := risingPart a
  obtain ⟨i,j,h,p⟩ := Embeds.higman ch (fun k => l (f k))
  apply b.1 _ _ (inc h)
  rw [e (f i),e (f j)]
  exact .meet (ok h) (unpackList Subtype.val (fun _ _ s => s) p)

theorem exactRun (n : Nat) :
    Peak (fun k => ∃ x, Avoid Fits (fun i => Allowed (n+i)) k x) (run n) :=
  recordExact kruskal (fun i => ⟨pool (n+i) (n+i),fun _ h => h⟩)

/-- A letter is represented by its branching degree. The positive
root label marks the block, and all the other labels are zero. -/
def bud := root 0 []
def letter (a : Nat) := root 0 (List.replicate a bud)
def code (j : Nat) (w : List Nat) := root j (w.map letter)

theorem rootMem {a t h} {v : List Plant}
    (l : a ≤ t) (m : v.length ≤ t) (b : ∀ x ∈ v, x ∈ pool t h) :
    root a v ∈ pool t (h+1) := by
  rw [pool]
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le l),
    List.mem_map.mpr ⟨v,wordsMem m b,rfl⟩⟩

theorem within {j t w} (h : 3 ≤ t) (l : j ≤ t) (s : Words.Small t w) :
    Allowed t (code j w) := by
  have m : code j w ∈ pool t (t-3+1+1+1) := by
    apply rootMem l
    · rw [List.length_map]; exact s.1
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    apply rootMem (Nat.zero_le _)
    · rw [List.length_replicate]; exact s.2 _ ha
    intro y hy
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hy
    exact rootMem (Nat.zero_le _) (Nat.zero_le _) (fun _ e => by cases e)
  rw [show t-3+1+1+1 = t by omega] at m
  exact m

theorem letterReflect {a b} (p : Fits (letter a) (letter b)) : a ≤ b := by
  cases p with
  | meet _ r =>
    have h := r.short
    rwa [List.length_replicate,List.length_replicate] at h
  | dive e q =>
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp e
    cases q with
    | dive u => cases u
    | meet _ r =>
      have h := r.short
      rw [List.length_replicate,List.length_nil] at h
      omega

theorem rowReflect {x y : List Nat}
    (p : Embeds Fits (x.map letter) (y.map letter)) : Words.Fits x y := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => exact .nil
    | cons => cases p
  | cons b y ih =>
    cases x with
    | nil => exact Embeds.empty _
    | cons a x =>
      cases p with
      | drop q => exact .drop (ih q)
      | keep r q => exact .keep (letterReflect r) (ih q)

theorem tags : Coding Words.Fits Words.Small Fits Allowed code 3 := by
  refine ⟨fun h _ l s => within h l s,?_⟩
  intro i j x y hi _ p
  cases p with
  | meet l r => exact ⟨l,rowReflect r⟩
  | dive e q =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
    cases q with
    | meet h => omega
    | dive u s =>
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp u
      cases s with
      | meet h => omega
      | dive m => cases m

theorem packedBound {n : Nat} (h : 3 ≤ n) : bank Words.run n n - n ≤ run n := by
  obtain ⟨x,p,_⟩ := pack tags (f:=Words.run) (fun t => (Words.exactRun t).1)
    n n h (Nat.le_refl _)
  exact (exactRun n).2 _ ⟨x,p⟩

theorem aboveWords {n : Nat} (h : 3 ≤ n) : Words.run n < run n := by
  apply Nat.lt_of_lt_of_le _ (packedBound h)
  apply enrich _ (by omega)
  intro m l
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Words.extendsVector (by omega : 0 < m)
    (Nat.le_refl _))

theorem beatsInput {n : Nat} (h : 3 ≤ n) : n < run n :=
  have a : 0 < n := by omega
  Nat.lt_trans (Vectors.square n a)
    (Nat.lt_trans (Words.extendsVector a (Nat.le_refl _)) (aboveWords h))

end Garden

theorem fifthLarge : 4 ≤ fifthEntry :=
  Nat.le_trans fourthLarge (Nat.le_of_lt fifthWins)

theorem sixthWins : fifthEntry < sixthEntry :=
  Garden.beatsInput (Nat.le_trans (by decide : 3 ≤ 4) fifthLarge)

end
end TreeColors
