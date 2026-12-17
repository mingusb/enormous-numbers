import ColorFractionTime

/-! A one-dimensional synchronous cellular automaton. Each cell sees
only the old states at its two neighbours and itself. -/
namespace TreeColors
open Classical
noncomputable section
namespace Cells
open Rewrite

inductive Cell where
  | blank | base | fuel | sweep
  | idle (k : Nat)
  | head (k : Nat)
  deriving DecidableEq
open Cell

abbrev Triple := Cell × Cell × Cell
abbrev Rule := Triple → Cell
abbrev Tape := Int → Cell
def dead : Tape := fun _ => blank
def tick (R : Rule) (w : Tape) : Tape :=
  fun z => R (w (z-1),w z,w (z+1))
def Move (R : Rule) (u v : Tape) :=
  u ≠ dead ∧ tick R u = v

def alphabet (n : Nat) : List Cell :=
  [blank,base,fuel,sweep] ++
  ((List.range (2*n+1)).map idle ++ (List.range (2*n+1)).map head)
def sites (n : Nat) := (-1 : Int) :: (List.range (n+1)).map Int.ofNat

def Limited {A : Type} (X : List A) (L : List Cell) (f : A → Cell) :=
  ∀ i, (i ∈ X → f i ∈ L) ∧ (i ∉ X → f i = blank)
def Budget (n : Nat) (R : Rule) (w : Tape) :=
  R (blank,blank,blank) = blank ∧
  Limited (Vanish.triples (alphabet n)) (alphabet n) R ∧
  Limited (sites n) (alphabet n) w
def Life (n k : Nat) :=
  ∃ R w, Budget n R w ∧ Path (Move R) k w dead
def run (n : Nat) := peak (Life n)

end Cells

def thirtiethEntry := Cells.run twentyNinthEntry

namespace Cells
open Cell Rewrite

theorem unique {R x i j} (p : Path (Move R) i x dead)
    (q : Path (Move R) j x dead) : i = j := by
  have d : Deterministic (Move R) := fun s t => s.2.symm.trans t.2
  have t : Terminal (Move R) dead := fun _ e => e.1 rfl
  exact Nat.le_antisymm (noShortcut (R:=Move R) d t p (convert q)) (noShortcut (R:=Move R) d t q (convert p))

theorem tables {A : Type} (X : List A) (L : List Cell) :
    ∃ T : List (A → Cell), ∀ f, Limited X L f → f ∈ T := by
  induction X with
  | nil =>
    refine ⟨[fun _ => blank],fun f h => List.mem_singleton.mpr ?_⟩
    exact funext (fun i => (h i).2 (by simp))
  | cons a X ih =>
    obtain ⟨T,h⟩ := ih
    let put := fun (f : A → Cell) v i => if i = a then v else f i
    refine ⟨T.flatMap (fun f => L.map (put f)),fun f p => ?_⟩
    let g := fun i => if i ∈ X then f i else blank
    have l : Limited X L g := by
      intro i
      constructor
      · intro m;rw [show g i = f i from ite_eq_left m]
        exact (p i).1 (List.mem_cons_of_mem _ m)
      exact fun m => ite_eq_right m
    refine List.mem_flatMap.mpr ⟨g,h _ l,List.mem_map.mpr
      ⟨f a,(p a).1 List.mem_cons_self,?_⟩⟩
    funext i
    by_cases s : i = a
    · simp [put,s]
    by_cases t : i ∈ X
    · simp [put,g,t,s]
    exact (ite_eq_right s).trans ((ite_eq_right t).trans ((p i).2 (by simp [s,t])).symm)

theorem attained (n) : Peak (Life n) (run n) := by
  obtain ⟨Y,l⟩ := tables (Vanish.triples (alphabet n)) (alphabet n)
  obtain ⟨Z,r⟩ := tables (sites n) (alphabet n)
  let L := Y.flatMap (fun R => Z.map (Prod.mk R))
  obtain ⟨b,u⟩ := Machine.boundOn L (fun p k => Path (Move p.1) k p.2 dead)
    (fun _ _ _ => unique)
  apply hasPeak (b:=b)
  · rintro i ⟨R,w,⟨_,a,c⟩,e⟩
    exact u _ (List.mem_flatMap.mpr ⟨_,l R a,List.mem_map.mpr ⟨_,r w c,rfl⟩⟩) _ e
  have z {A} (v : List A) : Limited v (alphabet n) (fun _ => blank) :=
    fun _ => ⟨fun _ => by simp [alphabet],fun _ => rfl⟩
  exact ⟨0,fun _ => blank,dead,⟨rfl,z _,z _⟩,.stay⟩

end Cells

end
end TreeColors
