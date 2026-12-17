import EtchingLookup

namespace Etching
open Classical Kinetic
noncomputable section
variable {M : Type 2}

namespace Frame
abbrev Wire (M : Type 2) := M → M
abbrev Bank (M : Type 2) := List (Wire M)

def start (s : Frame M) : Bank M :=
  [id,s.fst,s.snd,fun x => s.dig (s.count x + 1),s.bundle,fun _ => s.dig 0,
    fun _ => s.nats,fun _ => s.small]

def off (s : Frame M) (f : Wire M) : Wire M :=
  fun x => if ¬ f x = s.dig 1 then s.dig 1 else s.dig 0

def gather (s : Frame M) (f : Wire M) : Wire M :=
  fun x => s.set fun y => f (s.join x y) = s.dig 1

def unit (s : Frame M) (f : Wire M) : Wire M :=
  fun x => s.select (s.contains (f x))

def bond (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => s.join (f x) (g x)

def ramify (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => s.set (fun v => ∃ y, s.contains (f x) y ∧ s.join y (g (s.join x y)) = v)

def sameAt (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => if f x = g x then s.dig 1 else s.dig 0

def inAt (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => if s.contains (f x) (g x) then s.dig 1 else s.dig 0

def access (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => s.read (f x) (g x)

def single (s : Frame M) := [s.off,s.gather,s.unit]

def double (s : Frame M) := [s.bond,fun f g x => f (g x),s.ramify,s.sameAt,s.inAt,s.access]

end Frame

namespace Fits
open Frame
variable {s : Frame M} (a : Fits s)

def move (a : Fits s) (f : Channel) : Wire M :=
  fun y => showIn s (f (choose (a.pre y)))

theorem atPoint (f x) : a.move f (showIn s x) = showIn s (f x) := by
  have e := choose_spec (a.pre (showIn s x))
  rw [move,a.sameIn.mp e]

theorem agrees {f g} (w : ∀ x, showIn s (f x) = g (showIn s x)) :
    a.move f = g := by
  funext y
  obtain ⟨x,rfl⟩ := a.pre y
  exact (a.atPoint _ _).trans (w _)

theorem origin : starts.map a.move = s.start := by
  have l : a.move id = id := a.agrees fun _ => rfl
  have e : a.move step = fun x => s.dig (s.count x + 1) :=
    a.agrees fun x => by rw [step,a.numeral,a.scalar]
  simp only [starts,start,List.map_cons,List.map_nil,l,e,a.agrees a.leftSide,a.agrees a.rightSide,
    a.agrees a.cross,a.agrees (f:=fun _ => digit 0) (g:=fun _ => s.dig 0) (fun _ => a.numeral 0),
    a.agrees (f:=fun _ => numbers) (g:=fun _ => s.nats) (fun _ => a.numSet),
    a.agrees (f:=fun _ => labels) (g:=fun _ => s.small) (fun _ => a.labelSet)]

theorem invert (f) : a.move (inverter f) = s.off (a.move f) := by
  apply a.agrees
  intro x
  rw [inverter,off,a.atPoint]
  exact a.mark (by rw [on,← a.numeral,a.sameIn])

theorem collectAll (f) : a.move (collect f) = s.gather (a.move f) := by
  apply a.agrees
  intro x
  apply a.portMap
  intro y
  rw [on,← a.joined,a.atPoint,← a.numeral,a.sameIn]

theorem alone (f) : a.move (isolate f) = s.unit (a.move f) := by
  apply a.agrees
  intro x
  rw [unit,a.atPoint]
  exact a.take (a.inside _)

theorem connect (f g) : a.move (contact f g) = s.bond (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  rw [bond,contact,a.atPoint,a.atPoint,a.joined]

theorem composition (f g) : a.move (through f g) = fun x => a.move f (a.move g x) := by
  apply a.agrees
  intro x
  rw [a.atPoint,a.atPoint]
  rfl

theorem graphMap (f g) : a.move (parallel f g) = s.ramify (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  apply a.portMap
  intro v
  apply a.some
  intro y
  rw [a.atPoint,← a.joined,a.atPoint,← a.joined,a.sameIn,a.inside]

theorem compare (f g) : a.move (compareAt f g) = s.sameAt (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  rw [sameAt,compareAt,a.atPoint,a.atPoint]
  exact a.mark a.sameIn.symm

theorem member (f g) : a.move (Kinetic.inside f g) = s.inAt (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  rw [inAt,Kinetic.inside,a.atPoint,a.atPoint]
  exact a.mark (a.inside _ _)

theorem decode (f g) : a.move (decodeAt f g) = s.access (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  rw [access,decodeAt,a.atPoint,a.atPoint,a.lookup]

end Fits

end
end Etching
