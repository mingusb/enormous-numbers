import ColorProduct

/-! Exact mixing in a four-state system. All probability matrices are
strictly positive and doubly stochastic. Their common denominator is
16 r. Products act on integer weights before division. -/
namespace TreeColors
noncomputable section
namespace Mix
open Vanish

abbrev Four (A : Type) := A × A × A × A
abbrev Mass := Four Int
abbrev Kernel := Four Mass

def Each {A} (P : A → Prop) (v : Four A) :=
  P v.1 ∧ P v.2.1 ∧ P v.2.2.1 ∧ P v.2.2.2
def total (v : Mass) := v.1 + v.2.1 + v.2.2.1 + v.2.2.2
def flat (v : Mass) := v.2.1 = v.1 ∧ v.2.2.1 = v.1 ∧ v.2.2.2 = v.1
def step (K : Kernel) (v : Mass) : Mass :=
  let row := fun a : Mass => a.1*v.1 + dot a.2 v.2
  (row K.1,row K.2.1,row K.2.2.1,row K.2.2.2)
def evolve (ks : List Kernel) (v : Mass) := ks.foldr step v

def radius (n : Nat) := 21 * cap n
def near (r : Nat) (x : Int) := (x-4*(r : Int)).natAbs ≤ r

def Fair (r : Nat) (K : Kernel) :=
  Each (Each (near r)) K ∧
  Each (fun row => total row = 16*(r : Int)) K ∧
  ∀ v, total (step K v) = 16*(r : Int)*total v

def Budget (n : Nat) (S : List Kernel) :=
  S.length ≤ 2*(n+6)^2 ∧ ∀ K ∈ S, Fair (radius n) K
def Mixed (S : List Kernel) (k : Nat) :=
  ∃ ks : List Kernel, ks.length = k ∧ (∀ K ∈ ks, K ∈ S) ∧ ∀ v, flat (evolve ks v)
def First (n : Nat) (S : List Kernel) (k : Nat) :=
  Budget n S ∧ Mixed S k ∧ ∀ m, Mixed S m → k ≤ m
def size (n : Nat) := peak (fun k => ∃ S, First n S k)

end Mix

def twentyFifthEntry := Mix.size twentyFourthEntry

namespace Mix
open Vanish

def four {A : Type} (l : List A) :=
  l.flatMap (fun a => (triples l).map (Prod.mk a))

theorem fourMem {A : Type} {P : A → Prop} {l : List A}
    (e : ∀ a, P a → a ∈ l) (v : Four A) (p : Each P v) : v ∈ four l :=
  List.mem_flatMap.mpr ⟨_,e _ p.1,List.mem_map.mpr ⟨_,
    triple (e _ p.2.1) (e _ p.2.2.1) (e _ p.2.2.2),rfl⟩⟩

theorem interval (r : Nat) (a : Int) (e : near r a) :
    a ∈ (List.range (5*r+1)).map Int.ofNat := by
  unfold near at e
  exact List.mem_map.mpr ⟨a.toNat,List.mem_range.mpr (by omega),by change (a.toNat : Int) = a;omega⟩

theorem finite (n : Nat) :
    ∃ b, ∀ S k, First n S k → k ≤ b := by
  let l := four (four ((List.range (5*radius n+1)).map Int.ofNat))
  let w := words l (2*(n+6)^2)
  obtain ⟨v,e⟩ := Machine.boundOn w (First n)
    (fun _ _ _ a h => Nat.le_antisymm (a.2.2 _ h.2.1) (h.2.2 _ a.2.1))
  refine ⟨v,fun S k p => e _ (wordsMem p.1.1 ?_) k p⟩
  exact fun K t => fourMem (fourMem (interval _)) K (p.1.2 _ t).1

theorem positive (n) : 0 < radius n :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < n+7))

theorem uniform {S k} (p : Mixed S k) : 0 < k := by
  obtain ⟨ks,rfl,_,z⟩ := p
  cases ks with
  | nil =>
    have h : (0 : Int) = 1 := (z (1,0,0,0)).1
    omega
  | cons => exact Nat.succ_pos _

end Mix

end
end TreeColors
