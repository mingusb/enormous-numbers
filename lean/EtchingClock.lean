import EtchingFlow

namespace Etching
open Classical Kinetic
noncomputable section
variable {M : Type 2}

namespace Frame

def volume (s : Frame M) : Bank M → Nat
  | [] => 1
  | f :: l => s.volume l + 2^(s.count (f (s.dig 0))) * s.volume l.tail
termination_by l => l.length
decreasing_by all_goals simp <;> omega

def grow (s : Frame M) (l : Bank M) : Bank M :=
  (fun _ => s.dig (s.volume l)) :: l ++
    s.single.flatMap (fun u => l.map u) ++
    s.double.flatMap (fun b => l.flatMap (fun f => l.map (b f)))

def epoch (s : Frame M) : Nat → Bank M
  | 0 => s.start
  | n+1 => s.grow (s.epoch n)

def tick (s : Frame M) : Nat → Nat
  | 0 => 0
  | n+1 => s.volume (s.epoch (s.tick n))

end Frame

namespace Fits
open Frame
variable {s : Frame M} (a : Fits s)

theorem sameVolume (l : Line) : total l = s.volume (l.map a.move) := by
  induction l using total.induct with
  | case1 => rw [total,List.map_nil,volume]
  | case2 f l ih j =>
    have r : l.tail.map a.move = (l.map a.move).tail := by cases l <;> rfl
    rw [total,List.map_cons,volume,ih,j,r,active,lamps,a.scalar,← a.atPoint,a.numeral]

theorem sameSingle (l : Line) :
    (unary.flatMap (fun u => l.map u)).map a.move = s.single.flatMap (fun u => (l.map a.move).map u) := by
  have n : a.move ∘ inverter = s.off ∘ a.move := funext (a.invert)
  have u : a.move ∘ collect = s.gather ∘ a.move := funext (a.collectAll)
  have w : a.move ∘ isolate = s.unit ∘ a.move := funext (a.alone)
  simp only [unary,single,List.flatMap_cons,List.flatMap_nil,List.map_append,
    List.map_nil,List.map_map,n,u,w]

theorem twoAt (l : Line) {b : Channel → Channel → Channel} {c : Wire M → Wire M → Wire M}
    (e : ∀ f g, a.move (b f g) = c (a.move f) (a.move g)) :
    (l.flatMap fun f => l.map (b f)).map a.move =
    (l.map a.move).flatMap fun f => (l.map a.move).map (c f) := by
  rw [List.map_flatMap,List.flatMap_map]
  congr 1
  funext f
  rw [List.map_map,List.map_map]
  exact congrArg (fun q => l.map q) (funext (e f))

theorem sameDouble (l : Line) :
    (binary.flatMap fun b => l.flatMap fun f => l.map (b f)).map a.move =
    s.double.flatMap fun b => (l.map a.move).flatMap fun f => (l.map a.move).map (b f) := by
  have w := a.twoAt l (b:=through) (c:=fun f g x => f (g x)) a.composition
  simp only [binary,double,List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_nil]
  rw [a.twoAt l a.connect,w,a.twoAt l a.graphMap,a.twoAt l a.compare,
    a.twoAt l a.member,a.twoAt l a.decode]

theorem agreesOnGrowth (l) : (spawn l).map a.move = s.grow (l.map a.move) := by
  rw [spawn,grow,List.map_append,List.map_append,List.map_cons,a.sameSingle,a.sameDouble]
  have e : a.move (fun _ => digit (total l)) = fun _ => s.dig (s.volume (l.map a.move)) :=
    a.agrees (fun _ => by rw [a.numeral,a.sameVolume])
  rw [e]

theorem sameRow (n) : (row n).map a.move = s.epoch n := by
  induction n with
  | zero => exact a.origin
  | succ n ih => rw [row,epoch,a.agreesOnGrowth,ih]

include a in
theorem sameTick (k) : pulse k = s.tick k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pulse,tick,heat,a.sameVolume,a.sameRow,ih]

end Fits

end
end Etching
