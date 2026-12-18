import CanopyThreshold
import NovaGrowth

/-! Comparison only. Receive a polymorphic message in the algebra
of tiles. Naturality means the re-encoding loses no information. -/

namespace Canopy.Bridge
open Galleries
noncomputable section

def tiles : Algebra := ⟨Tile,fun m => .pixel m.2 m.1, Tile.lay⟩

def receive (u : Message) : Tile := u.val tiles

def transmit : Tile → Message
  | .pixel a n => send (n,a)
  | .lay x y => tie (transmit x) (transmit y)

theorem sent (t) : receive (transmit t) = t := by
  induction t with
  | pixel => rfl
  | lay x y a b =>
    change Tile.lay (receive (transmit x)) (receive (transmit y)) = _
    rw [a,b]

theorem returned (u) : transmit (receive u) = u := by
  apply Subtype.ext
  funext a
  exact u.property tiles a (fun t => (transmit t).val a) (fun _ => rfl) (fun _ _ => rfl)

theorem faithful {x y} : receive x = receive y ↔ x = y :=
  ⟨fun e => by rw [← returned x,← returned y,e],congrArg receive⟩

def filterOf.{u} (s : Socket.{u}) : Galleries.Filter.{u} :=
  ⟨s.current.1,s.link.1,s.free,s.link.2,s.current.2,s.memory⟩

def socketOf.{u} (s : Galleries.Filter.{u}) : Socket.{u} :=
  ⟨box s.tone,⟨s.target,s.apply⟩,s.trail,s.ground⟩

def pickPort (x : Site) (b : Bool) := x.circuit (b.toNat)

def palette (x : Site) : Palette :=
  ⟨fun b => receive (pickPort x b).message,fun b => (pickPort x b).counter,
   fun b => filterOf (pickPort x b).low,fun b => filterOf (pickPort x b).middle,
   fun b => filterOf (pickPort x b).high,fun b => filterOf (pickPort x b).top⟩

def unitOf (p : Palette) (b : Bool) : UnitPort :=
  ⟨transmit (p.images b),p.light b,
   socketOf (p.matte b),socketOf (p.silk b),socketOf (p.satin b),socketOf (p.gloss b)⟩

theorem paired (x b) : unitOf (palette x) b = pickPort x b := by
  simp only [unitOf,palette,returned]
  rfl

theorem palette_eq {x y} : palette x = palette y ↔ ∀ b, pickPort x b = pickPort y b := by
  constructor
  · intro e b
    rw [← paired x,← paired y,e]
  intro h
  unfold palette
  rw [show pickPort x = pickPort y from funext h]

def readSite (x : Site) : Image := (fun k => receive (x.channel k.val),palette x)

def writeSite (p : Image) : Site :=
  ⟨fun j => if h : j < 25 then transmit (p.1 ⟨j,h⟩) else number 0,
   fun n => unitOf p.2 (decide (n ≠ 0))⟩

theorem unplug (p b) : pickPort (writeSite p) b = unitOf p.2 b := by cases b <;> rfl

theorem onto (p) : readSite (writeSite p) = p := by
  apply Prod.ext
  · funext i
    simp only [readSite,writeSite,dite_eq_left i.isLt,sent]
  change palette (writeSite p) = _
  simp only [palette,unplug,unitOf,sent]
  rfl

theorem uniform (n) : readSite (station n) = solid n := rfl

end
end Canopy.Bridge
