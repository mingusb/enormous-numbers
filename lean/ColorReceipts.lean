import ColorPointer

namespace TreeColors
open Classical
noncomputable section
namespace Receipts
open Query Suite

abbrev Test := Tape → Prop
abbrev Box := Test × Test
abbrev Family := List Box

def hits : Nat → Tape → Tape → Nat
  | 0,_,_ => 0
  | k+1,x,y => (x 0 && y 0).toNat + hits k (fun i => x (i+1)) (fun i => y (i+1))

def accepts (B : Box) (x y : Tape) := B.1 x ∧ B.2 y
def safe (k : Nat) (B : Box) := ∀ x y, accepts B x y → hits k x y ≠ 1

def cover (k : Nat) (l : Family) :=
  (∀ B ∈ l, safe k B) ∧ ∀ x y, hits k x y = 0 → ∃ B ∈ l, accepts B x y

def cost (k) := minimum (fun r => ∃ l, cover k l ∧ l.length = r)

end Receipts

def fortyFifthEntry := Receipts.cost (Reactor.total fortyFourthEntry)

namespace Receipts
open Query Suite

theorem equal {m x y} (h : Agree m x y) (z) : hits m x z = hits m y z := by
  induction m generalizing x y z with
  | zero => rfl
  | succ m ih =>
    rw [hits,hits,h 0 (by omega)]
    exact congrArg (_ + ·) (ih (fun i v => h _ (by omega)) _)

def rows (m : Nat) (u : Tape) : Box := (fun x => Agree m x u,fun y => hits m u y = 0)

theorem trivialCover (m) : cover m ((inputs m).map (rows m)) := by
  constructor
  · intro B e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
    rintro u v ⟨h,g⟩
    rw [equal h v,g];decide
  intro x y h
  obtain ⟨u,v,e⟩ := sampleOf m x
  exact ⟨rows m u,List.mem_map_of_mem v,e,(equal e y).symm.trans h⟩

theorem optimum (m) : (∃ l, cover m l ∧ l.length = cost m) ∧ cost m ≤ 2^m := by
  have v : ∃ l, cover m l ∧ l.length = 2^m :=
    ⟨_,trivialCover m,by simp [Suite.length]⟩
  have e := minimumSpec (P:=fun r => ∃ l, cover m l ∧ l.length = r) ⟨_,v⟩
  exact ⟨e.1,e.2 _ v⟩

abbrev Count := Tape → Tape → Nat
def cut (a b : Bool) (f : Count) : Count :=
  fun x y => f (front a x) (front b y)

def mass : Nat → Count → Nat
  | 0,f => f Blank Blank
  | k+1,f => mass k (cut false false f) + mass k (cut false true f) +
      mass k (cut true false f)

def weight (B : Box) : Count := fun x y => if accepts B x y then 1 else 0

theorem prepend (m x y a b) :
    hits (m+1) (front a x) (front b y) = (a && b).toNat + hits m x y := rfl

theorem monotone (m) {f g : Count} (u : ∀ x y, hits m x y = 0 → f x y ≤ g x y) :
    mass m f ≤ mass m g := by
  induction m generalizing f g with
  | zero => exact u _ _ rfl
  | succ m ih =>
    have t (a b) (h : (a && b) = false) : mass m (cut a b f) ≤ mass m (cut a b g) :=
      ih (fun x y e => u _ _ (by rw [prepend,e,h];rfl))
    rw [mass,mass]
    exact Nat.add_le_add (Nat.add_le_add (t _ _ rfl) (t _ _ rfl)) (t _ _ rfl)

theorem plus (m) (f g : Count) :
    mass m (fun x y => f x y + g x y) = mass m f + mass m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    have t (a b) : mass m (cut a b (fun x y => f x y + g x y)) =
        mass m (cut a b f) + mass m (cut a b g) := ih _ _
    simp only [mass,t];omega

theorem constant (m t) : mass m (fun _ _ => t) = 3^m*t := by
  induction m with
  | zero => exact (Nat.one_mul t).symm
  | succ m ih =>
    rw [mass,Nat.pow_succ]
    unfold cut
    rw [ih]
    grind

def either (p : Test) : Test := fun x => p (front false x) ∨ p (front true x)
def left (B : Box) : Box := (either B.1, B.2 ∘ front false)
def right (B : Box) : Box := (B.1 ∘ front false, either B.2)

theorem both {m B} (s : safe (m+1) B) : safe m (left B) ∧ safe m (right B) := by
  constructor
  · rintro x y ⟨a,b⟩ e
    rcases a with u|u
    · exact s _ _ ⟨u,b⟩ (by rw [prepend,e];rfl)
    exact s _ _ ⟨u,b⟩ (by rw [prepend,e];rfl)
  rintro x y ⟨a,b⟩ e
  rcases b with u|u
  · exact s _ _ ⟨a,u⟩ (by rw [prepend,e];rfl)
  exact s _ _ ⟨a,u⟩ (by rw [prepend,e];rfl)

end Receipts

end
end TreeColors
