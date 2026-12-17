import ExchangeCodec

namespace Exchanges
open Classical
noncomputable section

open Parity (Sample Probe Channel)

def part.{i} (p : Parcel.{i}) : Channel.{i} :=
  ⟨p.contents.1,p.output,p.contents.2,p.history,p.reader,p.spare⟩

def fromPart.{i} (s : Channel.{i}) : Parcel.{i} :=
  ⟨jot s.atNow,s.earlier,s.dst,s.arrow,s.extra⟩

def packet (w : Tray) : Sample :=
  ⟨fun b => send (w b).id,fun b => (w b).credit,
   fun b => part (w b).first,fun b => part (w b).second,
   fun b => part (w b).third,fun b => part (w b).fourth⟩

def store (s : Sample) : Tray := fun b =>
  ⟨post (s.key b),s.count b,fromPart (s.u b),fromPart (s.v b),
   fromPart (s.w b),fromPart (s.z b)⟩

@[simp] theorem packed (s : Sample) : packet (store s) = s := by
  simp only [packet,store,mutualKey]
  rfl

def lens (p : Probe) : Lens := fun w => post (p (packet w))

def includes (a : List Probe) (b : List Lens) := ∀ f ∈ a, lens f ∈ b

theorem includes.sum {a b c d} (h : includes a c) (e : includes b d) :
    includes (a++b) (c++d) := by
  intro x w
  rcases List.mem_append.mp w with l | r
  · exact List.mem_append_left _ (h x l)
  exact List.mem_append_right _ (e x r)

abbrev Place := Bool × Nat

def pick (r : Drawer → Drawer → List Letter) (p : Place) : Lens := fun t =>
  ((r (t p.1) (t (!p.1)))[p.2]?).getD (address 0)

def both (l : List Nat) : List Place :=
  l.map (false,·) ++ l.map (true,·)

theorem picked {r n} {p : Place} (h : p.2 < n) : pick r p ∈ scans r n := by
  have a (b : Bool) : b ∈ sides := by cases b <;> simp [sides]
  exact List.mem_flatMap.mpr ⟨_,a p.1,List.mem_flatMap.mpr
    ⟨_,a (!p.1),List.mem_map.mpr ⟨_,List.mem_range.mpr h,rfl⟩⟩⟩

theorem indexSet {l : List Probe} {r n} (positions : List Place) (m : ∀ p ∈ positions, p.2 < n)
    (e : l.map lens = positions.map (pick r)) : includes l (scans r n) := by
  intro f b
  have t := List.mem_map_of_mem (f:=lens) b
  rw [e] at t
  obtain ⟨p,h,y⟩ := List.mem_map.mp t
  rw [← y]
  exact picked (m p h)

end
end Exchanges
