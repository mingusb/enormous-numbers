import HarmonicsKeys

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}

theorem Gate.trueBit (e : Desk I) : Gate (F:=fixedAt Bool) e (fun _ _ => true) 2 :=
  Gate.source (v:=fun _ => true) e (primitive (b:=onBit) (by simp [fixed]))
theorem Gate.falseBit (e : Desk I) : Gate (F:=fixedAt Bool) e (fun _ _ => false) 2 :=
  Gate.source (v:=fun _ => false) e (primitive (b:=offBit) (by simp [fixed]))

theorem Gate.base {u : ∀ Y, I Y → Point.{0}} (a : Gate (F:=fixedAt Point.{0}) e u n) :
    Gate (F:=fixedAt Type) e (fun Y i => (u Y i).1) (n+1) := by
  have h : Fed (I:=fixedAt Point.{0}) (F:=fixedAt Type) (fun _ v => v.1) 0 :=
    primitive (b:=smallOf) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.fiber {u : ∀ Y, I Y → Point.{1}} (a : Gate (F:=fixedAt Point.{1}) e u n) :
    Gate (F:=fixedAt (Type 1)) e (fun Y i => (u Y i).1) (n+1) := by
  have h : Fed (I:=fixedAt Point.{1}) (F:=fixedAt (Type 1)) (fun _ v => v.1) 0 :=
    primitive (b:=memberOf) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.home {u : ∀ Y, I Y → Point.{2}} (a : Gate (F:=fixedAt Point.{2}) e u n) :
    Gate (F:=fixedAt (Type 2)) e (fun Y i => (u Y i).1) (n+1) := by
  have h : Fed (I:=fixedAt Point.{2}) (F:=fixedAt (Type 2)) (fun _ v => v.1) 0 :=
    primitive (b:=spaceOf) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.natural {u : ∀ Y, I Y → Nat} (a : Gate (F:=fixedAt Nat) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embed (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Nat) (F:=fixedAt Point.{2}) (fun _ v => embed v) 0 :=
    primitive (b:=clockIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.binary {u : ∀ Y, I Y → Bool} (a : Gate (F:=fixedAt Bool) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embed (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Bool) (F:=fixedAt Point.{2}) (fun _ v => embed v) 0 :=
    primitive (b:=bitIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.assertion {u : ∀ Y, I Y → Prop} (a : Gate (F:=fixedAt Prop) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embed (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Prop) (F:=fixedAt Point.{2}) (fun _ v => embed v) 0 :=
    primitive (b:=flagIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.object {u : ∀ Y, I Y → Type} (a : Gate (F:=fixedAt Type) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedOne (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Type) (F:=fixedAt Point.{2}) (fun _ v => embedOne v) 0 :=
    primitive (b:=domainIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.item {u : ∀ Y, I Y → Point.{0}} (a : Gate (F:=fixedAt Point.{0}) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedOne (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Point.{0}) (F:=fixedAt Point.{2}) (fun _ v => embedOne v) 0 :=
    primitive (b:=smallIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.level {u : ∀ Y, I Y → (Type 1)} (a : Gate (F:=fixedAt (Type 1)) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedTwo (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt (Type 1)) (F:=fixedAt Point.{2}) (fun _ v => embedTwo v) 0 :=
    primitive (b:=familyIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.higher {u : ∀ Y, I Y → Point.{1}} (a : Gate (F:=fixedAt Point.{1}) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedTwo (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Point.{1}) (F:=fixedAt Point.{2}) (fun _ v => embedTwo v) 0 :=
    primitive (b:=memberIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.series {u : ∀ Y, I Y → (Type 2)} (a : Gate (F:=fixedAt (Type 2)) e u n) :
    Gate (F:=fixedAt (Type 2)) e (fun Y i => List (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt (Type 2)) (F:=fixedAt (Type 2)) (fun _ v => List v) 0 :=
    primitive (b:=busOf) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.emptyBus {u : ∀ Y, I Y → (Type 2)} (a : Gate (F:=fixedAt (Type 2)) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedTwo ([] : List (u Y i))) (n+1) := by
  have h : Fed (I:=fixedAt (Type 2)) (F:=fixedAt Point.{2}) (fun _ v => embedTwo ([] : List v)) 0 :=
    primitive (b:=idle) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.hom {a b : ∀ Y, I Y → Type 2}
    (u : Gate (F:=fixedAt (Type 2)) e a n) (v : Gate (F:=fixedAt (Type 2)) e b m) :
    Gate (F:=fixedAt (Type 2)) e (fun Y i => a Y i → b Y i) (max n m+2) := by
  have h : Fed (I:=bundle (fixedAt (Type 2)) (fixedAt (Type 2)))
      (F:=fixedAt (Type 2)) (fun _ i => i.1 → i.2) 0 := primitive (b:=mapOf) (by simp [fixed])
  exact ((u.pair v).link h).grow (by omega)

abbrev Node := fixedAt Point.{2}

theorem Gate.probed {a b c : ∀ Y, I Y → Point.{2}} (u : Gate (F:=Node) e a n)
    (v : Gate (F:=Node) e b m) (w : Gate (F:=Node) e c k) :
    Gate (F:=Flag) e (fun Y i => observed (a Y i) (b Y i) (c Y i)) (max n (max m k)+3) := by
  have h : Fed (I:=bundle Node (bundle Node Node)) (F:=Flag)
      (fun _ i => observed i.1 i.2.1 i.2.2) 0 := primitive (b:=behavior) (by simp [fixed])
  exact ((u.pair (v.pair w)).link h).grow (by omega)

theorem Gate.linked {a b c : ∀ Y, I Y → Point.{2}} (u : Gate (F:=Node) e a n)
    (v : Gate (F:=Node) e b m) (w : Gate (F:=Node) e c k) :
    Gate (F:=Flag) e (fun Y i => appendable (a Y i) (b Y i) (c Y i)) (max n (max m k)+3) := by
  have h : Fed (I:=bundle Node (bundle Node Node)) (F:=Flag)
      (fun _ i => appendable i.1 i.2.1 i.2.2) 0 := primitive (b:=send) (by simp [fixed])
  exact ((u.pair (v.pair w)).link h).grow (by omega)

end
end Harmonics
