import ColorGaps

namespace TreeColors
noncomputable section
namespace Desk

def Spectrum (f : Rate) (n v : Nat) :=
  ∃ p, depth p ≤ 2*n ∧ Solves f p n v

theorem bounded (f n) : ∃ b, ∀ v, Spectrum f n v → v ≤ b := by
  obtain ⟨b,h⟩ := Machine.boundOn (pool (2*n)) (fun p v => Solves f p n v)
    (fun _ _ _ a c => (List.cons.inj (unique a c)).1)
  exact ⟨b,fun _ ⟨p,d,u⟩ => h p (covers d) _ u⟩

theorem next {f n p v} (h : 256 ≤ n) (s : depth p ≤ n) (u : Solves f p n v) :
    Spectrum f n (v+1) :=
  ⟨.seq p .inc,by simp only [depth];omega,.seq u .inc⟩
end Desk

namespace Clocks
open Desk

def asks (f n d) := 0 < d ∧ Spectrum f n d

def displays (x : Rate) (d : Nat) :=
  ∃ b, ∃ decode : Rate, ∀ i, b ≤ i → decode (x i) = i % d

def serves (f n m) (x : Rate) :=
  (∀ i, x i < m) ∧
  (∀ i j, x i = x j → x (i+1) = x (j+1)) ∧
  ∀ d, asks f n d → displays x d

def price (f n) := minimum (fun m => ∃ x, serves f n m x)
def run := price Trials.run
end Clocks

namespace Clocks
open Desk

def common (f n k) := 0 < k ∧ ∀ d, asks f n d → d ∣ k
def lcm (f n) := minimum (common f n)

theorem least (f n) : common f n (lcm f n) ∧ ∀ k, common f n k → lcm f n ≤ k := by
  obtain ⟨b,u⟩ := bounded f n
  exact minimumSpec ⟨Ratio.fact b,Ratio.factPos b,fun d h => Ratio.divides h.1 (u d h.2)⟩

theorem cancel {a b d : Nat} (e : a % d = b % d) : d ∣ b - a := by
  obtain ⟨i,j,h⟩ := Nat.mod_eq_mod_iff.mp e
  have s : d ∣ i*d - j*d := Nat.dvd_sub (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
  rwa [show i*d-j*d=b-a by omega] at s

theorem reversible {k} (a : 0 < k) (i j : Nat) :
    i % k = j % k ↔ (i+1) % k = (j+1) % k := by
  constructor
  · intro e
    rw [← Nat.mod_add_mod i k 1,← Nat.mod_add_mod j k 1,e]
  intro e
  have p (x : Nat) : (x+1+(k-1))%k = x%k := by
    rw [show x+1+(k-1)=x+k by omega,Nat.add_mod_right]
  rw [← p i,← p j,← Nat.mod_add_mod (i+1) k,← Nat.mod_add_mod (j+1) k,e]

theorem realize {f n k} (h : common f n k) : serves f n k (fun i => i%k) :=
  ⟨fun i => Nat.mod_lt i h.1,fun i j => (reversible h.1 i j).mp,
    fun d s => ⟨0,fun a => a%d,fun i _ => Nat.mod_mod_of_dvd i (h.2 d s)⟩⟩

theorem sync {f n m x} (a : serves f n m x) {i j} (e : x i = x j) (l : i < j) :
    common f n (j-i) := by
  have forward (t : Nat) : x (i+t) = x (j+t) := by
    induction t with
    | zero => exact e
    | succ t ih => exact a.2.1 _ _ ih
  refine ⟨by omega,?_⟩
  intro d p
  obtain ⟨t,g,q⟩ := a.2.2 d p
  have w : (i+t)%d=(j+t)%d := by
    rw [← q _ (by omega),← q _ (by omega),forward t]
  simpa only [Nat.add_sub_add_right] using cancel w

theorem lower {f n m x} (a : serves f n m x) : lcm f n ≤ m := by
  apply Incidence.capacity (x:=x) (y:=id)
  · exact fun i _ => ⟨_,a.1 i,rfl⟩
  intro i j h g e
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := (least f n).2 _ (sync a e l)
    omega
  · exact l
  have := (least f n).2 _ (sync a e.symm l)
  omega

theorem exactPrice (f n) : price f n = lcm f n := by
  have a := realize (least f n).1
  obtain ⟨⟨x,u⟩,v⟩ := minimumSpec (P:=fun m => ∃ x, serves f n m x) ⟨_,_,a⟩
  exact Nat.le_antisymm (v _ ⟨_,a⟩) (lower u)

theorem strict (f) : Escapes (price f) f := by
  intro n h p v s u
  rw [exactPrice]
  have a := (least f n).1
  exact Nat.le_of_dvd a.1 (a.2 (v+1) ⟨Nat.succ_pos _,Desk.next h s u⟩)
end Clocks

def seventyNinthEntry := Clocks.run seventyEighthEntry

theorem Altitude.stage79 : Altitude.Clears 2 Clocks.run :=
  Altitude.advance Altitude.levelOne (Clocks.strict _)

namespace PlotScale
theorem seventyNinthJump :
    repeatOp unit (Altitude.scale 2 seventyEighthEntry) seventyEighthEntry < seventyNinthEntry :=
  Altitude.stage79 seventyEighthLarge
end PlotScale

theorem seventyNinthWins : seventyEighthEntry < seventyNinthEntry :=
  Altitude.wins Altitude.stage79 seventyEighthLarge

theorem seventyNinthWider : Altitude.Wider seventySeventhEntry seventyEighthEntry seventyNinthEntry :=
  Altitude.wider Altitude.stage79 seventySeventhLarge seventyEighthWins

theorem seventyNinthLarge : 256 ≤ seventyNinthEntry :=
  Nat.le_trans seventyEighthLarge (Nat.le_of_lt seventyNinthWins)

end
end TreeColors
