import GalleryPair

namespace Galleries
open Classical
noncomputable section

open Exchanges (rounds start hue eligible)
attribute [local irreducible] swatches backgrounds depth rounds Exchanges.lenses Exchanges.checks Parity.depth

theorem stripTest : printAt 1 (face (fun x => ∃ i, x = solid i)) := by
  have u : printAt 0 calibrate := art.atom (by unfold backgrounds;exact List.mem_cons_self)
  apply (u.reflect.via (art.all _ _)).sameAs
  intro x _
  constructor
  · rintro ⟨y,a,_⟩
    exact ⟨_,a⟩
  rintro ⟨i,rfl⟩
  exact ⟨(fun _ => grey 0,{clear with light := fun _ => i}),rfl,trivial⟩

def together (j k : Nat) := hue rounds (start k) = hue rounds (start j)

def patch (j : Nat) : Plot Image :=
  face fun x => ∃ k, x = solid k ∧ together j k

theorem patchTest (j) : printAt layers (patch j) := by
  have a := agree (layoutTests rounds) (start j)
  apply ((stripTest.pad (Nat.le_add_right 1 _)).take a).sameAs
  intro x _
  constructor
  · rintro ⟨⟨k,rfl⟩,b⟩
    exact ⟨k,rfl,by rw [together,← asStart k];exact b⟩
  rintro ⟨k,rfl,b⟩
  exact ⟨⟨k,rfl⟩,by rw [together,← asStart k] at b;exact b⟩

def reach (g : Locks.Gate) (j : Nat) := join (pair g) (patch j)
def expose (g : Locks.Gate) (j : Nat) := meet (reach g j) (turn (reach g j))
def active (g : Locks.Gate) (j i : Nat) := ∃ k, together j k ∧ g i k

theorem attainable {g} (a : Spectrum.binary g) (j) : printAt (layers+2) (expose g j) := by
  have t := (printed a).via ((patchTest j).pad (Nat.le_succ _))
  exact t.take t.reflect

theorem exposure {g} {j i y} : reach g j (solid i) y ↔ active g j i := by
  constructor
  · rintro ⟨_,a,k,rfl,b⟩
    exact ⟨k,b,(answer _ _).mp a⟩
  rintro ⟨k,b,a⟩
  exact ⟨_,(answer _ _).mpr a,k,rfl,b⟩

theorem drawn {g j} (c) :
    project solid (expose g j) c ↔ active g j c.1 ∧ active g j c.2 :=
  and_congr exposure exposure

theorem pairs (k) : 2^k ≤ arrangements (k+1) := by
  induction k with
  | zero => decide
  | succ k h =>
    rw [Nat.pow_succ,arrangements]
    exact Nat.mul_le_mul h (by omega)

theorem supplies (m n : Nat) (h : m+4 ≤ n) : 1+2*2^m+2 ≤ arrangements n := by
  cases n with
  | zero => omega
  | succ k =>
    apply Nat.le_trans _ (pairs k)
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+3 ≤ k by omega)
    rw [Nat.pow_add] at a
    have v : 0 < 2^m := Nat.pow_pos (by decide)
    omega

set_option exponentiation.threshold 262144 in
theorem enough : layers+2 ≤ depth := by
  delta depth layers rounds
  exact supplies (2^18) (2^25) (by decide)

end
end Galleries
