import HarmonicsBase

namespace Harmonics
noncomputable section

def batch (a : List Nat) (p : Stream) := fun i => mix p i a

theorem plus (p : Stream) (i) (a b) :
    mix p i (a ++ b) = xor (mix p i a) (mix p i b) := by
  induction a with
  | nil => simp [mix]
  | cons j a h => simp only [List.cons_append,mix,h,Bool.xor_assoc]

theorem delayed (p : Stream) (i d) (b) :
    mix p i (b.map (fun j => d+j)) = mix p (i+d) b := by
  induction b with
  | nil => rfl
  | cons j b h => simp only [List.map_cons,mix,← Nat.add_assoc,h]

theorem spread (p : Stream) (a) (i x) :
    mix (fun j => p (j+x)) i a = mix p (i+x) a := by
  induction a with
  | nil => rfl
  | cons j a h =>
    simp only [mix,h]
    rw [Nat.add_right_comm i j x]

theorem distributes (p q : Stream) (a) (i) :
    mix (fun j => xor (p j) (q j)) i a = xor (mix p i a) (mix q i a) := by
  induction a with
  | nil => rfl
  | cons j a h =>
    simp only [mix,h]
    cases p (i+j) <;> cases q (i+j) <;> cases mix p i a <;> cases mix q i a <;> rfl

theorem silent (a i) : mix (fun _ => false) i a = false := by
  induction a with
  | nil => rfl
  | cons j a h => simp [mix,h]

theorem commute (p : Stream) (i a b) :
    mix (batch b p) i a = mix (batch a p) i b := by
  induction a with
  | nil => exact (silent b i).symm
  | cons j a h =>
    have w : batch (j::a) p = fun k => xor (p (k+j)) (batch a p k) := rfl
    rw [mix,w,distributes,spread,h]
    rfl

def cross (a b : List Nat) := a.flatMap (fun j => b.map (fun k => j+k))

theorem expanded (p : Stream) (i) (a b) :
    mix p i (cross a b) = mix (batch b p) i a := by
  induction a with
  | nil => rfl
  | cons j a h =>
    rw [show cross (j::a) b = b.map (fun k => j+k) ++ cross a b from rfl,plus,h,delayed]
    rfl

end
end Harmonics
