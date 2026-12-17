import ColorPackets

/-! Simultaneous bracket matching. One tile closes a string of unmatched
brackets, then opens a string on each of two tracks. The same sequence
of tiles must empty both stacks. Words list the most recent opening first. -/
namespace TreeColors
noncomputable section
namespace Duet
open Rewrite

abbrev Word := List Nat
abbrev Port := Word × Word
abbrev Tile := Port × Port
abbrev Board := Word × Word
abbrev Game := Board × List Tile

def Fits (p : Port) (s t : Word) := ∃ z, s = p.1 ++ z ∧ t = p.2 ++ z
def Move (D : List Tile) (s t : Board) :=
  ∃ q ∈ D, Fits q.1 s.1 t.1 ∧ Fits q.2 s.2 t.2

def small (n : Nat) (w : Word) := w.length ≤ n+1 ∧ ∀ a ∈ w, a ≤ n
def Small (n : Nat) (G : Game) :=
  small n G.1.1 ∧ small n G.1.2 ∧ G.2.length ≤ 2*n+1 ∧
  ∀ q ∈ G.2, small n q.1.1 ∧ small n q.1.2 ∧ small n q.2.1 ∧ small n q.2.2

def Clears (G : Game) (k : Nat) := Path (Move G.2) k G.1 ([],[])
def First (n : Nat) (G : Game) (k : Nat) :=
  Small n G ∧ Clears G k ∧ ∀ m, Clears G m → k ≤ m
def longest (n : Nat) := peak (fun k => ∃ G, First n G k)

end Duet

def fourteenthEntry := Duet.longest thirteenthEntry

namespace Duet

def pairs {A : Type} (l : List A) := l.flatMap (fun a => l.map (Prod.mk a))
theorem pair {A : Type} {l : List A} {a b} (s : a ∈ l) (t : b ∈ l) :
    (a,b) ∈ pairs l :=
  List.mem_flatMap.mpr ⟨_,s,List.mem_map.mpr ⟨_,t,rfl⟩⟩

theorem menu (n : Nat) : ∃ L : List Game, ∀ g, Small n g → g ∈ L := by
  let W := words (List.range (n+1)) (n+1)
  let T := words (pairs (pairs W)) (2*n+1)
  have ok {w} (h : small n w) : w ∈ W :=
    wordsMem h.1 (fun _ b => List.mem_range.mpr (Nat.lt_succ_of_le (h.2 _ b)))
  refine ⟨(pairs W).flatMap (fun a => T.map (Prod.mk a)),?_⟩
  rintro ⟨⟨s,t⟩,D⟩ ⟨x,y,b,h⟩
  have u : D ∈ T := by
    apply wordsMem b
    rintro ⟨⟨a,c⟩,⟨v,w⟩⟩ z
    obtain ⟨p,q,r,g⟩ := h _ z
    exact pair (pair (ok p) (ok q)) (pair (ok r) (ok g))
  exact List.mem_flatMap.mpr ⟨_,pair (ok x) (ok y),List.mem_map.mpr ⟨_,u,rfl⟩⟩

theorem attained (n) : Peak (fun k => ∃ G, First n G k) (longest n) := by
  obtain ⟨L,b⟩ := menu n
  obtain ⟨v,e⟩ := Machine.boundOn L (First n)
    (fun _ _ _ a h => Nat.le_antisymm (a.2.2 _ h.2.1) (h.2.2 _ a.2.1))
  apply hasPeak (b:=v)
  · exact fun _ ⟨G,t⟩ => e _ (b G t.1) _ t
  exact ⟨0,(([],[]),[]),by simp [Small,small],.stay,fun _ _ => Nat.zero_le _⟩

namespace Engine

def emptyStack : Word := [0]
def ones (k : Nat) := List.replicate k 1
def pushMany (n : Nat) : Tile := (([1],[]),([],ones n))
def stop (k : Nat) : Tile := (([k+2],[]),([0],[1,0]))
def recur (k : Nat) : Tile := (([k+2],[k+2,k+1]),([1],[]))
def popOne : Tile := (([0],[0]),([1],[]))
def close : Tile := (([0],[]),([0],[]))

def tiles (n : Nat) :=
  [pushMany n,popOne,close] ++
    ((List.range (n-1)).map stop ++ (List.range (n-1)).map recur)

def config (s : Word) (b : Nat) : Board := (s++emptyStack,ones b++emptyStack)
def game (n : Nat) : Game := (config [n] n,tiles n)

theorem size {n : Nat} (h : 4 ≤ n) : Small n (game n) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [small,game,config,emptyStack]; omega
  · simp [small,game,config,emptyStack,ones]; omega
  · simp [game,tiles]; omega
  intro q m
  change q ∈ tiles n at m
  simp only [tiles,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,
    List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl|rfl)|⟨k,t,rfl⟩|⟨k,t,rfl⟩ <;>
    simp [small,pushMany,ones,close,popOne,stop,recur] <;> omega

inductive Shape (n : Nat) : Tile → Prop
  | add : Shape n (pushMany n)
  | endRec (k) : Shape n (stop k)
  | expand (k) : Shape n (recur k)
  | drain : Shape n popOne
  | finish : Shape n close

theorem shape {n q} (b : q ∈ tiles n) : Shape n q := by
  simp only [tiles,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,
    List.not_mem_nil,or_false] at b
  rcases b with (rfl|rfl|rfl)|⟨k,_,rfl⟩|⟨k,_,rfl⟩
  · exact .add
  · exact .drain
  · exact .finish
  · exact .endRec k
  exact .expand k

theorem unique {n} : Rewrite.Deterministic (Move (tiles n)) := by
  rintro a b c ⟨p,v,⟨x,e,f⟩,⟨y,g,h⟩⟩ ⟨q,w,⟨u,i,j⟩,⟨t,k,l⟩⟩
  have s := e.symm.trans i
  have r := g.symm.trans k
  have eq : p = q := by
    cases shape v <;> cases shape w <;>
      simp [pushMany,stop,recur,popOne,close] at s r ⊢ <;> simp_all
  subst q
  have := List.append_cancel_left s
  have := List.append_cancel_left r
  subst u t
  exact Prod.ext (f.trans j.symm) (h.trans l.symm)

theorem terminal (n) : Rewrite.Terminal (Move (tiles n)) ([],[]) := by
  rintro s ⟨q,v,⟨x,e,_⟩,_⟩
  cases shape v <;> cases e

end Engine

end Duet

end
end TreeColors
