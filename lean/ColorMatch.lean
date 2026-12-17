import ColorStairScale

/-! The Post correspondence problem. The five distinguished letters in
the alphabet have no special status in the contest rules. -/
namespace TreeColors
noncomputable section
namespace MatchBox

inductive Sign where
  | ink (a : Option Nat)
  | bar
  | tick
  | start
  | stop
  deriving DecidableEq

open Sign
abbrev Strip := List Sign
abbrev Pair := Strip × Strip

def alphabet (n : Nat) : Strip :=
  [bar,tick,start,stop,ink none] ++ (List.range (n+1)).map (fun a => ink (some a))

def Small (n : Nat) (w : Strip) :=
  w ≠ [] ∧ w.length ≤ (n+6)^2 ∧ ∀ a ∈ w, a ∈ alphabet n
def Budget (n : Nat) (D : List Pair) :=
  D.length ≤ (n+6)^2 ∧ ∀ q ∈ D, Small n q.1 ∧ Small n q.2

def top (x : List Pair) := x.flatMap Prod.fst
def bot (x : List Pair) := x.flatMap Prod.snd
def Legal (D x : List Pair) := ∀ p ∈ x, p ∈ D
def Match (D : List Pair) (k : Nat) :=
  ∃ x, Legal D x ∧ x.length = k ∧ x ≠ [] ∧ top x = bot x
def First (n : Nat) (D : List Pair) (k : Nat) :=
  Budget n D ∧ Match D k ∧ ∀ m, Match D m → k ≤ m
def size (n : Nat) := peak (fun k => ∃ D, First n D k)

end MatchBox

def twentyThirdEntry := MatchBox.size twentySecondEntry

namespace MatchBox
open Sign

theorem attained (n : Nat) : Peak (fun k => ∃ D, First n D k) (size n) := by
  let W := words (alphabet n) ((n+6)^2)
  let L := words (Duet.pairs W) ((n+6)^2)
  have mem (u) (b : Small n u) : u ∈ W := wordsMem b.2.1 b.2.2
  have ok (D) (b : Budget n D) : D ∈ L :=
    wordsMem b.1 (fun p h => Duet.pair (mem _ (b.2 p h).1) (mem _ (b.2 p h).2))
  obtain ⟨v,e⟩ := Machine.boundOn L (First n)
    (fun _ _ _ a h => Nat.le_antisymm (a.2.2 _ h.2.1) (h.2.2 _ a.2.1))
  apply hasPeak (b:=v)
  · exact fun _ ⟨D,t⟩ => e _ (ok D t.1) _ t
  let D := [([bar],[bar])]
  have l : 1 ≤ (n+6)^2 := Nat.pow_pos (by omega)
  have t : Small n [bar] := ⟨by decide,l,by simp [alphabet]⟩
  refine ⟨1,D,⟨l,?_⟩,⟨D,fun _ x => x,rfl,by simp [D],rfl⟩,?_⟩
  · intro q m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨t,t⟩
  rintro _ ⟨x,_,rfl,p,_⟩
  exact List.length_pos_iff.mpr p

abbrev Text := List (Option Nat)

def left (x : Text) : Strip := x.flatMap (fun a => [tick,ink a])
def right (x : Text) : Strip := x.flatMap (fun a => [ink a,tick])

def tag (x : Duet.Word) : Text := x.map some
def state (s : Duet.Board) := tag s.1.reverse ++ none :: tag s.2
def startAt (s : Duet.Board) : Pair :=
  (start :: tick :: (right (state s) ++ [bar,tick]),[start])
def ending : Pair := ([stop],[tick,ink none,tick,bar,tick,stop])
def border : Pair := ([bar,tick],[tick,bar])
def tile (u v : Text) : Pair := (right v,left u)
def copy (a : Nat) := tile [some a] [some a]
def read (p : Duet.Tile) := state (p.1.1,p.2.1)
def write (p : Duet.Tile) := state (p.1.2,p.2.2)
def turn (p : Duet.Tile) := tile (read p) (write p)

def code (n : Nat) (G : Duet.Game) : List Pair :=
  [startAt G.1,ending,border] ++ ((List.range (n+1)).map copy ++ G.2.map turn)

end MatchBox

end
end TreeColors
