import ColorSylvester

namespace TreeColors
noncomputable section
namespace Wave

abbrev Seq := Nat → Int
def sum (f : Seq) : Seq
  | 0 => 0
  | i+1 => sum f i + f i
def raw (f : Seq) (i r : Nat) := sum (fun j => f (i+j)) r
def energy (f : Seq) (p r : Nat) := sum (fun i => raw f i r ^ 2) p
def meter (m p : Nat) (f : Seq) : Seq :=
  fun j => 4^(m+1-j) * energy f p (2^j)
inductive mix (m : Nat) : Seq → Prop
  | empty : mix m (fun _ => 0)
  | one {p : Nat} {f : Seq} (pos : 0 < p) (cycle : ∀ i, f (i+p) = f i) : mix m (meter m p f)
  | add {f g} : mix m f → mix m g → mix m (fun j => f j + g j)
  | times {f} (a : Nat) : mix m f → mix m (fun j => a * f j)
def loss (E : Seq) (j) := E j - E (j+1)
def enough (m b : Nat) :=
  ∀ E, mix m E → 0 < E 0 → ∃ j, j ≤ m ∧ 2^(j+1) ≤ b ∧ m*loss E j < E 0
def required (m) := minimum (enough m)
def cost (n) := required (Signals.time n)
end Wave

def sixtyNinthEntry := Wave.cost sixtyEighthEntry

namespace Wave
variable {m : Nat} {E : Seq}

theorem nonneg (h : mix m E) (j : Nat) : 0 ≤ E j := by
  induction h with
  | empty => exact Int.le_refl _
  | @one p f a c =>
    apply Int.mul_nonneg (Int.pow_nonneg (by decide))
    unfold energy
    clear a c
    induction p with
    | zero => exact Int.le_refl _
    | succ p ih => rw [sum];exact Int.add_nonneg ih (by rw [Int.pow_succ,Int.pow_one];exact Modes.square _)
  | add _ _ u v => exact Int.add_nonneg u v
  | times a _ ih => exact Int.mul_nonneg (Int.natCast_nonneg _) ih

theorem upper (m) : enough m (2^(m+1)) := by
  intro f h p
  apply Classical.byContradiction
  intro no
  have step (j) (s : j ≤ m) : f 0 ≤ m*loss f j := by
    apply Int.le_of_not_gt
    exact fun t => no ⟨_,s,Nat.pow_le_pow_right (by decide) (by omega),t⟩
  have rest (j) (g : j ≤ m+1) : (j:Int)*f 0 + m*f j ≤ m*f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      have a := step j (by omega)
      rw [loss,Int.mul_sub] at a
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  have t := rest (m+1) (Nat.le_refl _)
  rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at t
  have q := Int.mul_nonneg (Int.natCast_nonneg m) (nonneg h (m+1))
  omega

theorem split (f : Seq) (a b : Nat) : sum f (a+b) = sum f a + sum (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [sum]
  | succ b ih =>
    rw [← Nat.add_assoc,sum,ih,sum]
    omega

theorem congr {f g : Seq} {a} (p : ∀ i, i < a → f i = g i) : sum f a = sum g a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [sum,sum,p a (by omega),ih (fun i v => p i (by omega))]

theorem sumLe {f g : Seq} {a} (p : ∀ i, i < a → f i ≤ g i) : sum f a ≤ sum g a := by
  induction a with
  | zero => exact Int.le_refl _
  | succ a ih =>
    rw [sum,sum]
    exact Int.add_le_add (ih (fun _ v => p _ (by omega))) (p a (by omega))

theorem linear (f g : Seq) (u v : Int) (a) :
    sum (fun i => u*f i + v*g i) a = u*sum f a + v*sum g a := by
  induction a with
  | zero => simp [sum]
  | succ a ih => rw [sum,ih,sum,sum];grind

theorem constant (v : Int) (n) : sum (fun _ => v) n = (n:Int)*v := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem shift {f : Seq} {p} (e : ∀ i, f (i+p) = f i) (b) :
    sum (fun i => f (b+i)) p = sum f p := by
  have u := split f b p
  rw [Nat.add_comm,split f p b] at u
  have g : (fun i => f (p+i)) = f := funext (fun i => by rw [Nat.add_comm,e])
  rw [g] at u
  omega

theorem pair (f : Seq) (i r : Nat) :
    raw f i (2*r) = raw f i r + raw f (i+r) r := by
  unfold raw
  rw [Nat.two_mul,split]
  simp only [Nat.add_assoc]

theorem decreases {f : Seq} {p} (u : ∀ i, f (i+p) = f i) (r : Nat) :
    energy f p (2*r) ≤ 4*energy f p r := by
  let a i := raw f i r ^ 2
  have h (i) : a (i+p) = a i := by
    unfold a raw
    simp only [Nat.add_right_comm i p,u]
  have t : energy f p (2*r) ≤ sum (fun i => 2*a i + 2*a (r+i)) p := by
    apply sumLe
    intro i _
    rw [pair,Nat.add_comm r i]
    unfold a
    have := Modes.square (raw f i r - raw f (i+r) r)
    grind
  change _ ≤ 4*sum a p
  rw [linear a (fun i => a (r+i)),shift h] at t
  omega

end Wave

end
end TreeColors
