import CanopyReach

/-! Auxiliary comparator. All the following gates are built only
from the network operations. They do not change the tree. -/

namespace Canopy.Witness
open Classical
noncomputable section

def no (p : Net) := Net.deny p p
def both (p q : Net) := no (.deny p q)
def someNat (i : Nat) (q : Net) := Net.hide 0 i q
def allNat (i : Nat) (q : Net) := no (someNat i (no q))
def someMap (i : Nat) (q : Net) := Net.hide 1 i q

def store (s : Frame) (i v : Nat) := setPort s 0 i v
def input (s : Frame) (i : Nat) (f : Scale) := setPort s 1 i f
def fn (s : Frame) (i : Nat) : Scale := s 1 i

variable {u : Scale} {p q : Net} {s : Frame} {i j k v : Nat} {f : Scale}

theorem not_iff : signal u (no p) s ↔ ¬signal u p s := by
  change (¬ (_ ∧ _)) ↔ _
  exact not_congr (iff_of_eq (and_self _))

theorem both_iff : signal u (both p q) s ↔ signal u p s ∧ signal u q s := by
  rw [both,not_iff,signal,not_not]

theorem exists_iff : signal u (someNat i q) s ↔ ∃ n : Nat, signal u q (store s i n) := Iff.rfl

theorem forall_iff : signal u (allNat i q) s ↔ ∀ n : Nat, signal u q (store s i n) := by
  simp only [allNat,not_iff,exists_iff,not_exists,not_not]

theorem map_iff : signal u (someMap i q) s ↔ ∃ g : Scale, signal u q (input s i g) := Iff.rfl

theorem read_after : signal u (.after i j) s ↔ natWire s i + 1 = natWire s j := Iff.rfl
theorem read_mul : signal u (.product i j k) s ↔ natWire s i * natWire s j = natWire s k := Iff.rfl
theorem read_add : signal u (.sum i j k) s ↔ natWire s i + natWire s j = natWire s k := Iff.rfl
theorem read_call : signal u (.apply 0 k i j) s ↔ fn s k (natWire s i) = natWire s j := Iff.rfl
theorem read_probe : signal u (.probe i j) s ↔ u (natWire s i) = natWire s j := Iff.rfl

theorem value_store (s i v j) : natWire (store s i v) j = if j = i then v else natWire s j := by
  by_cases h : j = i <;> simp [store,setPort,natWire,h] <;> rfl

theorem value_input : natWire (input s i f) j = natWire s j := rfl
theorem map_store : fn (store s i v) j = fn s j := rfl

theorem map_input (s i f j) : fn (input s i f) j = if j = i then f else fn s j := by
  by_cases h : j = i <;> simp [fn,input,setPort,h] <;> rfl

end
end Canopy.Witness
