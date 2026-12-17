import ColorRewrite

/-! A long forced derivation. The arrow operation occurs only in the
analysis of the eleven rules. -/
namespace TreeColors
noncomputable section
namespace Rewrite
open State

def Leads (x y : State) := ∃ k, Path Rule k x y

theorem prepend {x y z} (e : Rule x y) (p : Leads y z) : Leads x z := by
  obtain ⟨k,f⟩ := p
  exact ⟨_,.via e f⟩

theorem compose {x y z} (p : Leads x y) (q : Leads y z) : Leads x z := by
  obtain ⟨_,l⟩ := p
  obtain ⟨_,r⟩ := q
  exact ⟨_,chain l r⟩

theorem add (a b c d : Nat) (s r) :
    Leads (plus a b c d s r) (mult a b (c+d) s r) := by
  induction d generalizing c with
  | zero => exact ⟨1,.via .sum .stay⟩
  | succ d ih =>
    rw [show c + (d+1) = c+1 + d by omega]
    exact prepend .unit (ih _)

theorem multiply (a b c : Nat) (s r) :
    Leads (mult a b c s r) (run a (c+a*b) s r) := by
  induction b generalizing c with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨1,.via .product .stay⟩
  | succ b ih =>
    rw [Nat.mul_succ,show c+(a*b+a)=c+a+a*b by omega]
    exact prepend .group (compose (add a b c a s r) (ih _))

theorem execute (a k b : Nat) (s : List Nat) (r : Nat) :
    Leads (run a b (k::s) r) (run a (arrows a k b) s r) := by
  induction k generalizing b s with
  | zero =>
    rw [arrows]
    have p := multiply a b 0 s r
    rw [Nat.zero_add] at p
    exact prepend .base p
  | succ k ih =>
    induction b generalizing s with
    | zero => exact ⟨1,.via .one .stay⟩
    | succ b hb => exact prepend .expand (compose (hb (k::s)) (ih _ s))

theorem round {n} (h : 4 ≤ n) (r : Nat) :
    Leads (start n (r+1)) (start (PlotScale.unit n) r) := by
  have first : Rule (start n (r+1)) (run n n [n-2] r) := by
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [Nat.add_comm] at e
    subst n
    rw [Nat.add_sub_cancel]
    exact .launch
  exact prepend first (compose (execute n (n-2) n [] r) ⟨1,.via .result .stay⟩)

theorem rounds {n} (h : 4 ≤ n) (k : Nat) :
    Leads (start n k) (start (repeatOp PlotScale.unit k n) 0) := by
  induction k generalizing n with
  | zero => exact ⟨0,.stay⟩
  | succ k ih =>
    rw [Vectors.turn]
    exact compose (round h k) (ih (Nat.le_trans h (Nat.le_of_lt (PlotScale.rise h))))

theorem erase (n : Nat) : Path Rule n (drain n) (drain 0) := by
  induction n with
  | zero => exact .stay
  | succ n ih => exact .via .erase ih

theorem long {n} (h : 4 ≤ n) : repeatOp PlotScale.unit n n < proofLength n := by
  obtain ⟨k,p⟩ := rounds h n
  have e := chain p (.via .finish (erase _))
  unfold proofLength
  rw [exactDistance (R:=Rule) forced final e]
  omega

end Rewrite

theorem tenthLarge : 64 ≤ tenthEntry :=
  Nat.le_trans ninthLarge (Nat.le_of_lt tenthWins)

namespace PlotScale
theorem eleventhJump : repeatOp unit tenthEntry tenthEntry < eleventhEntry :=
  Rewrite.long (Nat.le_trans (by decide : 4 ≤ 64) tenthLarge)
end PlotScale

theorem eleventhWins : tenthEntry < eleventhEntry :=
  Nat.lt_trans (PlotScale.steps (Nat.le_trans (by decide : 4 ≤ 64) tenthLarge)
    (Nat.lt_of_lt_of_le (by decide : 0 < 64) tenthLarge)) PlotScale.eleventhJump

end
end TreeColors
