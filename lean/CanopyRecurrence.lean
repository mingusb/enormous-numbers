import CanopyLookup
import CanopyEscape

/-! A checkable, single network for a variable base and a variable
number of Knuth arrows. Ports 3, 4 and 5 carry the base, zero and one. -/

namespace Canopy.Witness
open Classical
noncomputable section

def rowZero := allNat 6 (someNat 7 (both (.product 3 6 7) (table 4 6 7)))
def colZero := allNat 6 (someNat 7 (both (.after 6 7) (table 7 4 5)))
def nextCell :=
  allNat 6 (allNat 7 (someNat 8 (both (.after 6 8)
    (someNat 9 (both (.after 7 9)
      (someNat 10 (both (table 8 7 10)
        (someNat 11 (both (table 6 10 11) (table 8 9 11))))))))))

def recurrence (a : Nat) (f : Scale) :=
  (∀ j, f (pack 0 j) = a*j) ∧
  (∀ i, f (pack (i+1) 0) = 1) ∧
  ∀ i j, f (pack (i+1) (j+1)) = f (pack i (f (pack (i+1) j)))

def rules := both rowZero (both colZero nextCell)

variable {s : Frame} {u : Scale}

theorem rowRead : signal u rowZero s ↔
    ∀ j, fn s 0 (pack (natWire s 4) j) = natWire s 3*j := by
  simp (disch := decide) [rowZero,forall_iff,exists_iff,both_iff,read_mul,lookup,
    map_store,value_store]

theorem columnRead : signal u colZero s ↔
    ∀ i, fn s 0 (pack (i+1) (natWire s 4)) = natWire s 5 := by
  simp (disch := decide) [colZero,forall_iff,exists_iff,both_iff,read_after,lookup,
    map_store,value_store]

theorem nextRead : signal u nextCell s ↔
    ∀ i j, fn s 0 (pack (i+1) (j+1)) = fn s 0 (pack i (fn s 0 (pack (i+1) j))) := by
  simp (disch := decide) [nextCell,forall_iff,exists_iff,both_iff,read_after,lookup,
    map_store,value_store]

theorem recurRead (h : natWire s 4 = 0) (e : natWire s 5 = 1) :
    signal u rules s ↔ recurrence (natWire s 3) (fn s 0) := by
  rw [rules,both_iff,both_iff,rowRead,columnRead,nextRead,h,e]
  rfl

def giant := someNat 3 (both (.probe 0 3) (someNat 5 (both (.after 4 5)
  (someMap 0 (both rules (table 3 3 1))))))

theorem giantRead {n x} : accepts u giant n x ↔
    ∃ f, recurrence (u n) f ∧ f (pack (u n) (u n)) = x := by
  have z : natWire (initial n x (x+1)) 4 = 0 := rfl
  have t : natWire (initial n x (x+1)) 0 = n := rfl
  have v : natWire (initial n x (x+1)) 1 = x := rfl
  simp (disch := decide) [accepts,giant,exists_iff,both_iff,read_probe,read_after,
    map_iff,rules,rowRead,columnRead,nextRead,lookup,value_store,value_input,
    map_input,z,t,v,recurrence]

end
end Canopy.Witness
