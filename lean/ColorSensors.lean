import ColorConstellation

namespace TreeColors
noncomputable section
namespace Sensors
open Suite Query Lot

abbrev Test := Nat → Bool
abbrev Panel := List Test
def distance (L : Panel) (x y : Nat) := tally L (fun f => f x ≠ f y)
def same (n x y : Nat) :=
  ∀ f, Allowed n f → ∀ z : Nat, f (z+x).testBit = f (z+y).testBit
def reliable (n : Nat) (L : Panel) :=
  ∀ x y, 2*distance L x y ≤ L.length → same n x y

def size (n) := minimum (fun k => ∃ L, reliable n L ∧ L.length = k)

end Sensors

def fiftyFirstEntry := Sensors.size fiftiethEntry

namespace Sensors
open Suite Lot

theorem visible {n x y} (s : x ≤ y) (h : same n x y) : 2^horizon n ∣ y-x := by
  apply (Dial.silence n (y-x)).mp
  intro f e z
  have v := Dial.times (Dial.quiet (Nat.dvd_refl (2^horizon n))) x f e
  have t := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0 < 2) (n:=horizon n))
  have o := h _ e (z+2^horizon n*x-x)
  rw [show z+2^horizon n*x-x+x=z+2^horizon n*x by omega,
    show z+2^horizon n*x-x+y=(z+(y-x))+2^horizon n*x by omega,v,v] at o
  exact o.symm

theorem residue {n x y} (v : x%2^horizon n = y%2^horizon n) : same n x y := by
  intro f e z
  apply universal n _ e
  apply Dial.equalMod.mpr
  rw [Nat.add_mod,Nat.add_mod z y,v]

theorem apart {n x y} (a : x < 2^horizon n) (b : y < 2^horizon n)
    (g : same n x y) : x = y := by
  rcases Nat.lt_trichotomy x y with u|u|u
  · have w := Nat.le_of_dvd (by omega : 0 < y-x) (visible (Nat.le_of_lt u) g)
    omega
  · exact u
  have v : same n y x := fun f e z => (g f e z).symm
  have w := Nat.le_of_dvd (by omega : 0 < x-y) (visible (Nat.le_of_lt u) v)
  omega

def simplex : Nat → Panel
  | 0 => [fun _ => false]
  | k+1 =>
    (simplex k).map (fun f x => f (x/2)) ++
    (simplex k).map (fun f x => (x.testBit 0) ^^ f (x/2))

theorem begins (k) : ∃ L : Panel, simplex k = (fun _ => false)::L ∧ L.length+1 = 2^k := by
  induction k with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ k ih =>
    obtain ⟨L,t,e⟩ := ih
    rw [simplex,t,List.map_cons,List.cons_append]
    refine ⟨_,rfl,?_⟩
    simp only [List.length_append,List.length_map,List.length_cons,Nat.pow_succ]
    omega

theorem dist (k x y) (h : x%2^k ≠ y%2^k) : 2*distance (simplex k) x y = 2^k := by
  induction k generalizing x y with
  | zero => rw [Nat.pow_zero] at h;omega
  | succ k ih =>
    unfold distance
    rw [simplex,tallyDouble,tallyMap,tallyMap]
    by_cases s : x.testBit 0 = y.testBit 0
    · have t : x/2%2^k ≠ y/2%2^k := by
        intro g
        apply h
        apply Dial.equalMod.mp
        rintro (_|i) b
        · exact s
        rw [Nat.testBit_succ,Nat.testBit_succ]
        exact Dial.equalMod.mpr g _ (by omega)
      have u := ih _ _ t
      unfold distance at u
      have m (a b c : Bool) : ((a ^^ b) ≠ (a ^^ c)) = (b ≠ c) := by
        cases a <;> cases b <;> cases c <;> simp
      simp only [s,m,Nat.pow_succ]
      omega
    rw [tally,tally,← sumAdd]
    apply Eq.trans (b := 2 * sum (simplex k) (fun _ => 1))
    · apply congrArg (fun f => 2 * sum (simplex k) f)
      funext f
      dsimp only
      have z (a b c d : Bool) (v : a ≠ b) :
          (a ^^ c) ≠ (b ^^ d) ↔ c = d := by
        cases a <;> cases b <;> cases c <;> cases d <;> simp_all
      simp only [z _ _ _ _ s]
      split <;> grind
    rw [Wire.const]
    obtain ⟨L,v,e⟩ := begins k
    rw [v,List.length_cons,Nat.mul_one,e,Nat.pow_succ,Nat.mul_comm]

theorem enough (n) : ∃ L, reliable n L ∧ L.length+1 = 2^horizon n := by
  obtain ⟨L,v,e⟩ := begins (horizon n)
  refine ⟨L,?_,e⟩
  intro x y h
  apply residue
  apply Classical.byContradiction
  intro q
  have u := dist _ _ _ q
  rw [v] at u
  simp only [distance,tally,sumStep,ne_eq,not_true_eq_false,ite_false,Nat.zero_add] at u h
  omega

end Sensors

end
end TreeColors
