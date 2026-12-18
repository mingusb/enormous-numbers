import ClockEnvironments

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

universe u v
variable {I : Type 17} {A : Type u} {B : Type v}

def StackAt (s : Stack) (n : Nat) := ∀ w ∈ s, Powered w n
def Safe (r : Nat) (o : Op) : Prop := ∀ {s n}, StackAt s n → StackAt (o s) (n+(r+128))
def Checked (r : Nat) (xs : List Op) : Prop := ∀ o ∈ xs, Safe r o

variable {r : Nat}

theorem restrictStack {a : Wire} {s : Stack} {n} (h : StackAt (a::s) n) : StackAt s n :=
  fun w hw => h w (List.mem_cons_of_mem a hw)

theorem firstWire {a : Wire} {s : Stack} {n} (h : StackAt (a::s) n) : Powered a n :=
  h a List.mem_cons_self

theorem preserve {s : Stack} {n} (h : StackAt s n) : StackAt s (n+(r+128)) :=
  fun w hw => Powered.up (h w hw) (Nat.le_add_right _ _)

theorem zeroStack (n) : StackAt [] n := fun _ h => by cases h

theorem addTop {a : Wire} {s : Stack} {n} (h : StackAt s n) (p : Powered a (n+(r+128))) :
    StackAt (a::s) (n+(r+128)) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|e
  · exact p
  · exact preserve h w e

theorem send0 {a : Type} {x : a} (p : Known.{16,1} palette x (r+128)) :
    Safe r (post.{0} x) := by
  intro s n h
  apply addTop h
  intro I e c m _
  exact carries0 ((p.use e).up (by omega))

theorem send9 {a : Type 9} {x : a} (p : Known.{16,10} palette x (r+128)) :
    Safe r (post.{9} x) := by
  intro s n h
  apply addTop h
  intro I e c m _
  exact carries9 ((p.use e).up (by omega))

theorem stocked {l} (h : Inventory l) : Checked r l := by
  intro o ho
  rcases h o ho with ⟨_,x,hx,rfl⟩|⟨_,x,hx,rfl⟩
  · exact send0 (hx.up (by omega))
  · exact send9 (hx.up (by omega))

theorem safeUnary {g : Wire → Wire} (p : ∀ {a n}, Powered a n → Powered (g a) (n+(r+128))) :
    Safe r (unary g) := by
  intro s n h
  cases s with
  | nil => exact zeroStack _
  | cons a s => exact addTop (restrictStack h) (p (firstWire h))

theorem safeBinary {g : Wire → Wire → Wire}
    (p : ∀ {a b n}, Powered a n → Powered b n → Powered (g a b) (n+(r+128))) :
    Safe r (binary g) := by
  intro s n h
  rcases s with _|⟨b,_|⟨a,s⟩⟩
  · exact zeroStack _
  · exact zeroStack _
  · have t := restrictStack h
    exact addTop (restrictStack t) (p (firstWire t) (firstWire h))

theorem applyWorks [Track.{u}] [Track.{v}] [Track.{max u v}] {f x : I → Cell}
    (h : ∀ i, read (A → B) (f i) (fun g => read A (x i) (fun a => tag.{v} (g a))) ≠ .dead) :
    ∃ (g : I → A → B) (a : I → A), (∀ i, f i = tag.{max u v} (g i)) ∧
      (∀ i, x i = tag.{u} (a i)) := by
  have hf (i : I) : ∃ g : A → B, tag.{max u v} g = f i := by
    have w := h i
    rw [Dovetail.Code.read] at w
    split at w
    · assumption
    · contradiction
  have hx (i : I) : ∃ a : A, tag.{u} a = x i := by
    have w := h i
    rw [Dovetail.Code.read, dite_eq_left (hf i), Dovetail.Code.read] at w
    split at w
    · assumption
    · contradiction
  exact ⟨fun i => choose (hf i), fun i => choose (hx i), fun i => (choose_spec (hf i)).symm,
    fun i => (choose_spec (hx i)).symm⟩

def enclosed.{i,j} (X : Type i) (Y : Type j) [Track.{i}] [Track.{j}] [Track.{max i j}]
    (f : Wire) (e : Context) :=
  if h : ∃ g : X → Y, ∀ a, tag.{j} (g a) = f (tag.{i} a :: e) then tag.{max i j} (choose h)
  else .dead

theorem closeWorks [Track.{u}] [Track.{v}] [Track.{max u v}] {f : Wire} {c : I → Context}
    (h : ∀ i, enclosed A B f (c i) ≠ .dead) :
    ∃ g : I → A → B, (∀ i a, f (tag.{u} a :: c i) = tag.{v} (g i a)) ∧
      (fun i => enclosed A B f (c i)) = fun i => tag.{max u v} (g i) := by
  have hg (i : I) : ∃ g : A → B, ∀ a, tag.{v} (g a) = f (tag.{u} a :: c i) := by
    have w := h i
    rw [enclosed] at w
    split at w
    · assumption
    · contradiction
  exact ⟨fun i => choose (hg i),fun i a => (choose_spec (hg i) a).symm,
    funext fun i => by rw [enclosed, dite_eq_left (hg i)]⟩

end
end ReturnLaw.Transfer
