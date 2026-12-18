import CanopySoundings

/-! A message can be received in *any* algebra with an input
and a binary operation. It must commute with every homomorphism.
Sites have infinitely many channels. A panel samples a finite window. -/

namespace Canopy
noncomputable section

abbrev Datum.{u} := (A : Type u) × A
def box.{u} {A : Type u} (x : A) : Datum.{u} := ⟨A,x⟩

abbrev Mark := Nat × Datum.{4}

structure Algebra where
  space : Type 5
  input : Mark → space
  mix : space → space → space

def respects (f : (a : Algebra) → a.space) :=
  ∀ (a b : Algebra) (h : a.space → b.space),
    (∀ m, h (a.input m) = b.input m) →
    (∀ x y, h (a.mix x y) = b.mix (h x) (h y)) → h (f a) = f b

abbrev Message := { f : (a : Algebra) → a.space // respects f }

def send (m : Mark) : Message :=
  ⟨fun a => a.input m, fun _ _ _ e _ => e m⟩

def tie (u v : Message) : Message :=
  ⟨fun a => a.mix (u.val a) (v.val a), fun a b h e p => by
    rw [p,u.property a b h e p,v.property a b h e p]⟩

def bin.{u} (tag : Nat) (d : Datum.{u}) : Nat × Datum.{max (u+1) 4} :=
  (tag,box (ULift.up.{4} d))

def number (n : Nat) := send (bin 0 (box n))

structure Socket.{u} where
  current : Datum.{u}
  link : (B : Type u) × (current.1 → B)
  memory : List current.1
  free : Type u

def vacant.{u} : Socket.{u} :=
  ⟨box (ULift.up.{u} 0),⟨ULift.{u} Nat,id⟩,[],ULift.{u} Nat⟩

structure UnitPort where
  message : Message
  counter : Nat
  low : Socket.{0}
  middle : Socket.{1}
  high : Socket.{2}
  top : Socket.{3}

def rest : UnitPort := ⟨number 0,0,vacant,vacant,vacant,vacant⟩

structure Site where
  channel : Nat → Message
  circuit : Nat → UnitPort

def station (n : Nat) : Site := ⟨fun _ => number n,fun _ => rest⟩

end
end Canopy
