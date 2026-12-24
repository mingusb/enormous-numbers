import SetTrace
namespace SetCoding
open Descriptive Descriptive.GameComparison TreeNumber BeepName
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Dovetail BoardTransfer.Frame BlogExample

def graph (g : ℕ → ℕ) := ZFSet.range fun i => ZFSet.pair (N i) (N (g i))
def marks (P : ℕ → Prop) := ZFSet.range fun i : {i // P i} => N i.val
def dots (P : ℕ → ℕ → Prop) :=
  ZFSet.range fun p : {p : ℕ × ℕ // P p.1 p.2} => ZFSet.pair (N p.val.1) (N p.val.2)

theorem graphE {g : ℕ → ℕ} {i : ℕ} {y : Z} :
    E (graph g) (N i) y ↔ N (g i) = y := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := ZFSet.mem_range.mp h
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
    exact zfNumeralInjective a ▸ b
  · rintro rfl
    exact ZFSet.mem_range.mpr ⟨i,rfl⟩
theorem markE {P : ℕ → Prop} {i : ℕ} : N i ∈ marks P ↔ P i := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := ZFSet.mem_range.mp h
    exact zfNumeralInjective e ▸ k.property
  · intro h; exact ZFSet.mem_range.mpr ⟨⟨i,h⟩,rfl⟩
theorem dotsE {P : ℕ → ℕ → Prop} {i j : ℕ} : E (dots P) (N i) (N j) ↔ P i j := by
  constructor
  · intro h
    obtain ⟨⟨⟨k,l⟩,hkl⟩,e⟩ := ZFSet.mem_range.mp h
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
    exact (zfNumeralInjective a ▸ (zfNumeralInjective b ▸ hkl) : P i j)
  · intro h; exact ZFSet.mem_range.mpr ⟨⟨⟨i,j⟩,h⟩,rfl⟩

def Cell (M : Machine) (i : ℕ) (b : Bool) : Action :=
  match M[i]? with
  | none => .halt
  | some (l,h) => if b then h else l
theorem legal {M : Machine} (hm : M ∈ tables 1000) (i : ℕ) (b : Bool) :
    (Cell M i b).legal 1000 := by
  obtain ⟨len,ok⟩ := (job_table _ _).mp hm
  unfold Cell
  cases e : M[i]? with
  | none => exact True.intro
  | some r =>
    have valid : r.1.legal M.length ∧ r.2.legal M.length := ok r (List.mem_of_getElem? e)
    rw [len] at valid
    cases b
    · exact valid.1
    · exact valid.2

def dest : Action → ℕ
  | .halt => 0
  | .go _ _ j => j
def writes : Action → Bool
  | .halt => false
  | .go v _ _ => v
def rightward : Action → Bool
  | .halt => false
  | .go _ d _ => d

def encCol (f : ℕ → Action) : Col :=
  ⟨marks fun i => f i = .halt,marks fun i => writes (f i) = true,
    marks fun i => rightward (f i) = true,graph fun i => dest (f i)⟩

def Instr (C : Col) (i : ℕ) : Action → Prop
  | .halt => N i ∈ C.h
  | .go v d j => N i ∉ C.h ∧ (N i ∈ C.v ↔ v = true) ∧ (N i ∈ C.d ↔ d = true) ∧
    j < 1000 ∧ E C.f (N i) (N j)
def Encodes (M : Machine) (L H : Col) :=
  Total (N 1000) L.f ∧ Total (N 1000) H.f ∧
  ∀ i < 1000, Instr L i (Cell M i false) ∧ Instr H i (Cell M i true)
theorem encTotal (f : ℕ → Action) (ok : ∀ i, (f i).legal 1000) :
    Total (N 1000) (encCol f).f := by
  unfold Total
  rw [forFin]
  intro i _
  have h := ok i
  have b : dest (f i) < 1000 := by
    cases e : f i with
    | halt => exact Nat.zero_lt_succ _
    | go v d j => rw [e] at h; exact h
  exact ⟨_,numeralMem _ _ b,graphE.mpr rfl,fun _ _ e => graphE.mp e⟩
theorem encInstr (f : ℕ → Action) (ok : ∀ i, (f i).legal 1000) (i : ℕ) :
    Instr (encCol f) i (f i) := by
  have h := ok i
  cases e : f i <;> rw [e] at h <;>
    simp [Instr,encCol,markE,graphE,e,writes,rightward,dest,Action.legal] at *
  assumption

theorem encodeTable {M : Machine} (hm : M ∈ tables 1000) :
    ∃ L H, Encodes M L H := by
  have ok (b : Bool) : ∀ i, (Cell M i b).legal 1000 := fun i => legal hm i b
  exact ⟨encCol (fun i => Cell M i false),encCol (fun i => Cell M i true),
    encTotal _ (ok false),encTotal _ (ok true), fun i _ =>
      ⟨encInstr _ (ok false) i,encInstr _ (ok true) i⟩⟩

theorem readCell (C : Col) (h : Total (N 1000) C.f) (i : ℕ) :
    ∃ a : Action, a.legal 1000 ∧ (i < 1000 → Instr C i a) := by
  by_cases hi : i < 1000
  · by_cases stop : N i ∈ C.h
    · exact ⟨.halt,True.intro,fun _ => stop⟩
    obtain ⟨j,hj,edge,_⟩ := exFin.mp (h _ (numeralMem _ _ hi))
    exact ⟨.go (decide (N i ∈ C.v)) (decide (N i ∈ C.d)) j,hj,fun _ =>
      ⟨stop,decide_eq_true_iff.symm,decide_eq_true_iff.symm,hj,edge⟩⟩
  exact ⟨.halt,True.intro,fun hi' => (hi hi').elim⟩

theorem readTable {L H : Col} (hl : Total (N 1000) L.f) (hh : Total (N 1000) H.f) :
    ∃ M ∈ tables 1000, Encodes M L H := by
  let l i := choose (readCell L hl i)
  let r i := choose (readCell H hh i)
  let M : Machine := (List.range 1000).map fun i => (l i,r i)
  have len : M.length = 1000 := by simp [M]
  refine ⟨M,(job_table _ _).mpr ⟨len,?_⟩,hl,hh,?_⟩
  · intro row hrow
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrow
    change (l i).legal M.length ∧ (r i).legal M.length
    rw [len]
    exact ⟨(choose_spec (readCell L hl i)).1,(choose_spec (readCell H hh i)).1⟩
  · intro i hi
    have cell : M[i]? = some (l i,r i) := by simp [M,hi]
    simp only [Cell,cell,ite_false,ite_true,Bool.false_eq_true]
    exact ⟨(choose_spec (readCell L hl i)).2 hi,(choose_spec (readCell H hh i)).2 hi⟩

end
end SetCoding
