import ColorAssemble

/-! The mortality threshold for bounded palettes of 3 by 3 integer
matrices. We represent their product by its action on integer columns. -/
namespace TreeColors
noncomputable section
namespace Vanish

abbrev Column := Int × Int × Int
abbrev Matrix := Column × Column × Column

def dot (u v : Column) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def act (m : Matrix) (v : Column) := (dot m.1 v, dot m.2.1 v, dot m.2.2 v)
def applyAll (ms : List Matrix) (v : Column) := ms.foldr act v

def triples {A : Type} (l : List A) :=
  l.flatMap (fun a => (Duet.pairs l).map (Prod.mk a))

def integers (b : Nat) :=
  (List.range (b+1)).flatMap (fun i : Nat => [(i : Int),-(i : Int)])
def cap (n : Nat) := (n+7)^((n+6)^2)
def menu (n : Nat) := triples (triples (integers (cap n)))
def Budget (n : Nat) (S : List Matrix) :=
  S.length ≤ 2*(n+6)^2 ∧ ∀ m ∈ S, m ∈ menu n

def Mortal (S : List Matrix) (k : Nat) :=
  ∃ ms : List Matrix, ms.length = k ∧ (∀ m ∈ ms, m ∈ S) ∧
    ∀ v, applyAll ms v = (0,0,0)
def First (n : Nat) (S : List Matrix) (k : Nat) :=
  Budget n S ∧ Mortal S k ∧ ∀ m, Mortal S m → k ≤ m
def size (n : Nat) := peak (fun k => ∃ S, First n S k)

end Vanish

def twentyFourthEntry := Vanish.size twentyThirdEntry

namespace Vanish

theorem triple {A} {a b c : A} {l} (x : a ∈ l) (y : b ∈ l) (z : c ∈ l) :
    (a,b,c) ∈ triples l :=
  List.mem_flatMap.mpr ⟨_,x,List.mem_map.mpr ⟨_,Duet.pair y z,rfl⟩⟩

theorem signs {i b : Nat} (e : i ≤ b) :
    (i : Int) ∈ integers b ∧ -(i : Int) ∈ integers b := by
  have t := List.mem_range.mpr (Nat.lt_succ_of_le e)
  exact ⟨List.mem_flatMap.mpr ⟨_,t,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨_,t,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

theorem nonempty {S k} (p : Mortal S k) : 0 < k := by
  obtain ⟨ms,rfl,_,z⟩ := p
  cases ms with
  | nil => have h := z (1,0,0); cases h
  | cons => exact Nat.succ_pos _

theorem attained (n : Nat) : Peak (fun k => ∃ S, First n S k) (size n) := by
  let l := words (menu n) (2*(n+6)^2)
  obtain ⟨v,e⟩ := Machine.boundOn l (First n)
    (fun _ _ _ a h => Nat.le_antisymm (a.2.2 _ h.2.1) (h.2.2 _ a.2.1))
  apply hasPeak (b:=v)
  · exact fun _ ⟨S,t⟩ => e _ (wordsMem t.1.1 t.1.2) _ t
  let c : Column := (0,0,0)
  let z : Matrix := (c,c,c)
  have w := (signs (Nat.zero_le (cap n))).1
  have h := triple w w w
  refine ⟨1,[z],⟨Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (by omega : 0 < n+6)),?_⟩,
    ⟨[z],rfl,fun _ p => p,?_⟩,fun _ p => nonempty p⟩
  · intro m p
    rw [List.mem_singleton.mp p]
    exact triple h h h
  intro v
  change act z v = _
  simp [act,dot,z,c]

end Vanish

end
end TreeColors
