import FusionDominance

/-! A uniform observation at a collision round. A single individual
has to make the prescribed response on every sample in the experiment. -/

namespace Fusion
open Classical
noncomputable section
universe i u v

structure Lab (I : Type i) where
  left : Rate
  right : Rate
  feed : I → Samples

def openLab (a b : Rate) : Lab Samples := ⟨a,b,id⟩
def push {I : Type i} (s : Lab I) (A : Type u) [Vessel A] : Lab (I × A) :=
  ⟨s.left,s.right,fun j => jar j.2 :: s.feed j.1⟩

def Seen {I : Type i} (s : Lab I) (b : I → Dot) (n : Nat) :=
  ∃ f ∈ cloud medium s.left s.right n, ∀ i, f (s.feed i) = b i
def Hit {I : Type i} (s : Lab I) {A : Type u} [Vessel A] (f : I → A) (n : Nat) :=
  Seen s (fun i => jar (f i)) n
def Source {A : Type u} [Vessel A] (x : A) (n : Nat) :=
  ∀ a b, Hit (openLab a b) (fun _ => x) n
def Domain (A : Type u) [Vessel A] (n : Nat) :=
  ∀ a b, Seen (openLab a b) (fun _ => name A) n

variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v}
  [Vessel A] [Vessel B] {x : I → Dot} {y : I → Dot} {k m n : Nat}

theorem useKit {l : List Reaction} (h : l ∈ recipes) {r : Reaction} (v : r ∈ l) : r ∈ medium :=
  List.mem_flatten.mpr ⟨l,h,v⟩

theorem labLeft (s : Lab I) : Hit s (fun _ => s.left) 0 :=
  ⟨one (fixed s.left),List.mem_cons_self,fun _ => rfl⟩

theorem labRight (s : Lab I) : Hit s (fun _ => s.right) 0 :=
  ⟨one (fixed s.right),List.mem_cons_of_mem _ List.mem_cons_self,fun _ => rfl⟩

theorem Seen.weaken (p : Seen s x k) (h : k ≤ n) : Seen s x n :=
  let ⟨_,b,a⟩ := p
  ⟨_,stays b h,a⟩
theorem Hit.weaken {f : I → A} (p : Hit s f k) (h : k ≤ n) : Hit s f n :=
  Seen.weaken p h
theorem Source.weaken {v : A} (p : Source v k) (h : k ≤ n) : Source v n :=
  fun a b => (p a b).weaken h
theorem Domain.weaken (p : Domain A k) (h : k ≤ n) : Domain A n :=
  fun a b => (p a b).weaken h

theorem Seen.change (p : Seen s x k) (h : ∀ i, x i = y i) : Seen s y k :=
  (funext h) ▸ p

theorem repack {f : I → A} {g : I → B} (p : Hit s f k) (h : ∀ i, jar (f i) = jar (g i)) :
    Hit s g k := Seen.change p h

theorem Hit.eqn {f g : I → A} (p : Hit s f k) (h : ∀ i, f i = g i) : Hit s g k :=
  (funext h) ▸ p

theorem Source.use {v : A} (p : Source v k) (s : Lab I) : Hit s (fun _ => v) k :=
  let ⟨_,b,a⟩ := p s.left s.right
  ⟨_,b,fun i => a (s.feed i)⟩

theorem Domain.use (p : Domain A k) (s : Lab I) : Seen s (fun _ => name A) k :=
  let ⟨_,b,a⟩ := p s.left s.right
  ⟨_,b,fun i => a (s.feed i)⟩

theorem emitted {d : Dot} (s : Lab I) (h : emit d ∈ medium) :
    Seen s (fun _ => d) 1 := by
  obtain ⟨u,g,_⟩ := labLeft s
  exact ⟨_,collides h g g,fun _ => rfl⟩

theorem supplied {a : A} (h : prepared a ∈ medium) : Source a 1 :=
  fun _ _ => emitted _ h
theorem stocked (h : stock A ∈ medium) : Domain A 1 :=
  fun _ _ => emitted _ h

theorem Seen.join (p : Seen s x k) (q : Seen s y m) {w : Dot → Dot → Dot}
    (h : cross w ∈ medium) : Seen s (fun i => w (x i) (y i)) (max k m + 1) := by
  obtain ⟨f,hf,a⟩ := p
  obtain ⟨g,hg,b⟩ := q
  exact ⟨_,collides h hf hg,fun i => congr (congrArg w (a i)) (b i)⟩

theorem Seen.turn (p : Seen s x k) {w : Dot → Dot} (h : touch w ∈ medium) :
    Seen s (fun i => w (x i)) (k+1) := by
  obtain ⟨f,hf,a⟩ := p
  have t := collides h hf hf
  rw [Nat.max_self] at t
  exact ⟨_,t,fun i => congrArg w (a i)⟩

theorem Hit.paid {f : Rate} {a b : Rate} (h : Hit (openLab a b) (fun _ => f) k)
    (e : k ≤ n) : 2 ^ (n+f n) < joint medium a b n :=
  let ⟨_,r,g⟩ := h
  component r e (g []).symm

theorem Source.paid {f : Rate} (h : Source f k) (e : k ≤ n) (a b : Rate) :
    2 ^ (n+f n) < joint medium a b n := (h a b).paid e

end
end Fusion
