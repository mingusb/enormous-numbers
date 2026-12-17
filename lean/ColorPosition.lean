import ColorPairSizes

namespace TreeColors
open Classical
noncomputable section
namespace Positions
open Blocks

abbrev Word := List Nat
abbrev Mask := Nat → Prop
def same (k : Nat) (I : Mask) (w v : Word) :=
  ∀ j, j < k → I j → w[j]? = v[j]?
def part (k) (l w : Word) := w.Sublist l ∧ w.length = k
def canonical {A : Type} (k) (I) (C : Word → A) (l) :=
  ∀ w v, part k l w → part k l v → (C w = C v ↔ same k I w v)
def long (n k : Nat) (l : Word) := ∃ a ∈ l, n+a+k+1 ≤ l.length
def found (n k N) (C : Ramsey.Paint) :=
  ∃ l : Word, l.Pairwise (· > ·) ∧ (∀ a ∈ l, a < N) ∧ long n k l ∧
    ∃ I, canonical k I C l
def avoids (n k N) := ∃ C, ¬found n k N C
def endPoint (n k) := peak (avoids n k)

end Positions

def sixtySeventhEntry := Positions.endPoint sixtySixthEntry sixtySixthEntry

namespace Positions
open Blocks
variable {A : Type} {U : Collection}

def sig (U : Collection) (f : Nat → A) := fun g : Nat → A => U (fun t => f t = g t)
def row (C : Word → A) (w : Word) := fun t => C (t::w)
def steady (U : Collection) (C : Word → A) (w) := ∃ y, U (fun t => row C w t = y)
def majority (U : Collection) (P : Word → Prop) (w : Word) := U (fun t => P (t::w))
def vote (U : Collection) : Nat → (Word → Prop) → Prop
  | 0,P => P []
  | k+1,P => vote U k (majority U P)
def extendMask (p : Prop) (I : Mask) : Mask
  | 0 => p
  | i+1 => I i

theorem heads {k I p a b w v} :
    same (k+1) (extendMask p I) (a::w) (b::v) ↔ (p → a=b) ∧ same k I w v := by
  constructor
  · intro h
    exact ⟨fun t => Option.some.inj (h 0 (by omega) t),fun j l q =>
      h (j+1) (by omega) q⟩
  rintro ⟨h,g⟩ (_|j) t u
  · exact congrArg some (h u)
  exact g j (by omega) u

theorem symmetric {k I w v} (h : same k I w v) : same k I v w :=
  fun j l p => (h j l p).symm

theorem signature (u : Ultra U) (f g : Nat → A) :
    sig U f = sig U g ↔ U (fun t => f t = g t) := by
  constructor
  · intro e
    change sig U f g
    rw [e]
    exact u.all (fun _ => rfl)
  intro e
  funext h
  exact propext ⟨fun w => u.up (u.meet e w) (fun _ l => l.1.symm.trans l.2),
    fun w => u.up (u.meet e w) (fun _ l => l.1.trans l.2)⟩

theorem correct (u : Ultra U) (P : SetN) : U (fun t => P t ↔ U P) := by
  by_cases h : U P
  · exact u.up h (fun _ a => ⟨fun _ => h,fun _ => a⟩)
  exact u.up (u.compl h) (fun _ a => iff_of_false a h)

theorem allOf {B : Type} (u : Ultra U) (l : List B) (P : B → SetN)
    (h : ∀ b ∈ l, U (P b)) : U (fun t => ∀ b ∈ l, P b t) := by
  induction l with
  | nil => exact u.all (by simp)
  | cons b l ih =>
    have a := ih (fun w e => h w (List.mem_cons_of_mem _ e))
    exact u.up (u.meet (h b List.mem_cons_self) a) (by simp [Maximal.Sub,both])

def subs : Word → List Word
  | [] => [[]]
  | a::l => subs l ++ (subs l).map (List.cons a)

theorem listed {w l} (h : List.Sublist w l) : w ∈ subs l := by
  induction h with
  | slnil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons_cons _ _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem faces (u : Ultra U) {k l} (P : Word → SetN) (a : ∀ w, U (P w)) :
    U (fun t => ∀ w, part k l w → P w t) :=
  u.up (allOf u (subs l) P (fun w _ => a w)) (fun _ e _ p => e _ (listed p.1))

def limit (U : Collection) (C : Word → A) := fun w => sig U (row C w)
abbrev Tests := List (Word → Prop)
def lift (U : Collection) (C : Word → A) (L : Tests) :=
  steady U C :: L.map (majority U)
def picked (U : Collection) (C : Word → A) (k : Nat) (I) :=
  extendMask (¬ vote U k (steady U C)) I

def agrees (U : Collection) (k) (L : Tests) (l) :=
  ∀ w, part k l w → ∀ P ∈ L, P w ↔ vote U k P

def realized (U : Collection) (C : Word → A) (w : Word) (t : Nat) :=
  steady U C w → U (fun s => row C w s = C (t::w))
def stored (U : Collection) (k) (C : Word → A) (l) :=
  ∀ t w, part k l (t::w) → realized U C w t

structure Ready (U : Collection) (k) (I) (C : Word → A) (L l) : Prop where
  colors : canonical k I C l
  flags : agrees U k L l
  kept : stored U k C l

structure Offer (U : Collection) (k) (C : Word → A) (L : Tests) (l : Word) (t : Nat) : Prop where
  fresh : ∀ b ∈ l, t > b
  actual : ∀ w, part k l w → realized U C w t
  flags : ∀ w, part k l w → ∀ P ∈ L, P (t::w) ↔ majority U P w
  sync : ∀ w v, part k l w → part k l v →
    (C (t::w) = C (t::v) ↔ limit U C w = limit U C v)
  old : ∀ w v, part k l w → part (k+1) l v →
    (C (t::w) = C v ↔ U (fun j => C (j::w) = C v))

theorem often (u : Ultra U) (k) (C : Word → A) (L l) : U (Offer U k C L l) := by
  have a := allOf u l (fun b t => t > b) (fun b _ => u.tail (b+1))
  have b : U (fun t => ∀ w, part k l w → realized U C w t) := by
    apply faces u
    intro w
    by_cases h : steady U C w
    · obtain ⟨x,r⟩ := h
      exact u.up r (fun t p _ => by change row C w t = x at p;unfold row at p;rw [p];exact r)
    exact u.all (fun _ p => False.elim (h p))
  have c : U (fun t => ∀ w, part k l w → ∀ P ∈ L, P (t::w) ↔ majority U P w) := by
    apply faces u
    intro w
    apply allOf u L
    exact fun P _ => correct u (fun t => P (t::w))
  have d : U (fun t => ∀ w, part k l w → ∀ v, part k l v →
      (C (t::w) = C (t::v) ↔ limit U C w = limit U C v)) := by
    apply faces u
    intro w
    apply faces u
    intro v
    simp only [limit,signature u]
    exact correct u _
  have e : U (fun t => ∀ w, part k l w → ∀ v, part (k+1) l v →
      (C (t::w) = C v ↔ U (fun j => C (j::w) = C v))) := by
    apply faces u
    intro w
    apply faces u
    intro v
    exact correct u _
  apply u.up (u.meet a (u.meet b (u.meet c (u.meet d e))))
  rintro _ ⟨i,j,m,p,q⟩
  exact ⟨i,j,m,fun w v s => p w s v,fun w v s => q w s v⟩

end Positions

end
end TreeColors
