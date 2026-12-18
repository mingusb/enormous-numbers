import CanopyLogic

namespace Canopy.Witness
open Classical
noncomputable section

/-- A two-dimensional table addressed by the pairing injection. -/
def table (i j k : Nat) : Net :=
  someNat 20 (both (.sum i j 20)
    (someNat 21 (both (.product 20 20 21)
      (someNat 22 (both (.sum 21 i 22) (.apply 0 0 22 k))))))

theorem lookup {u s i j k} (hi : i < 20) (hj : j < 20) (hk : k < 20) :
    signal u (table i j k) s ↔ fn s 0 (pack (natWire s i) (natWire s j)) = natWire s k := by
  have a : i ≠ 20 := by omega
  have b : i ≠ 21 := by omega
  have c : i ≠ 22 := by omega
  have d : k ≠ 20 := by omega
  have e : k ≠ 21 := by omega
  have f : k ≠ 22 := by omega
  have g : j ≠ 20 := by omega
  simp [table,exists_iff,both_iff,read_add,read_mul,read_call,value_store,
    map_store,a,b,c,d,e,f,g,pack]

end
end Canopy.Witness
