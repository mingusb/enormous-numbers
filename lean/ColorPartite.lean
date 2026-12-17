import ColorBoard

namespace TreeColors
open Classical
noncomputable section
namespace Partite
open Alphabet
variable {X : Type} {n r s : Nat} {L : List X} {G : Links X}

def pairs (L : List X) := L.flatMap fun a => L.map (fun b => (a,b))
def edges (L : List X) (G : Links X) (r s : Nat) :=
  (pairs L).filter (fun p => decide (G r s p.1 p.2))

theorem edge {x y : X} :
    (x,y) ∈ edges L G r s ↔ x ∈ L ∧ y ∈ L ∧ G r s x y := by
  simp [edges,pairs]
  grind

theorem trivialLift (a : 0 < n) (v : L ≠ []) (G : Links X) : Lift n [] L G := by
  refine ⟨X,L,G,v,fun _ _ => ⟨fun _ x => x,⟨fun _ _ h => h,fun _ _ _ _ _ _ _ => Iff.rfl⟩,
    fun _ _ => 0,fun _ _ => a,?_⟩⟩
  simp

def toNode (W : Nat → X) (w : Word) : Node X := (w.map W,0)

theorem insert (l : Line) (i) (w : Nat → X) :
    toNode w (fill l i) = (plant l w (w i),0) := by
  unfold fill toNode plant
  rw [List.map_map]
  congr 2
  funext e
  cases e <;> rfl

theorem one (a : 0 < n) (v : L ≠ []) (t : r < s) : Lift n [(r,s)] L G := by
  let E := edges L G r s
  by_cases emp : E = []
  · refine ⟨X,L,G,v,fun C _ => ⟨fun _ x => x,⟨fun _ _ h => h,fun _ _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ => 0,fun _ _ => a,?_⟩⟩
    intro i j g x u y w b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
    have z : (x,y) ∈ E := edge.mpr ⟨u,w,b⟩
    rw [emp] at z
    contradiction
  obtain ⟨⟨x,y⟩,m⟩ := List.exists_mem_of_ne_nil E emp
  let W := fun k => E.getD k (x,y)
  have all (k) : (W k).1 ∈ L ∧ (W k).2 ∈ L ∧ G r s (W k).1 (W k).2 := by
    apply edge.mp
    change W k ∈ E
    unfold W
    rw [List.getD_eq_getElem?_getD]
    cases e : E[k]? with
    | none => exact m
    | some b => exact List.mem_iff_getElem?.mpr ⟨_,e⟩
  obtain ⟨N,U⟩ := hj E.length Nat (List.range n)
  refine ⟨Node X,names L N,graph G r s x,?_,?_⟩
  · have e : ([],0) ∈ names L N := List.mem_flatMap.mpr ⟨[],wordsMem (by simp) (by simp),
      List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩⟩
    exact List.ne_nil_of_mem e
  intro C b
  let left := fun k => (W k).1
  let right := fun k => (W k).2
  let D := fun w => C r s (toNode left w) (toNode right w)
  obtain ⟨l,valid,len,q⟩ := U D (fun w => List.mem_range.mpr (b ..))
  obtain ⟨h,p⟩ := List.mem_iff_getElem?.mp valid.1
  subst N
  refine ⟨embed r s l W h, ⟨fun _ _ e =>
    listed p (fun k => ⟨(all k).1,(all k).2.1⟩) e,
    fun _ _ u x _ y _ => link t u p (fun k => (all k).2.2) _ x y⟩,
    fun _ _ => D (fill l 0),fun _ _ => b ..,?_⟩
  intro i j e u f w z d
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
  obtain ⟨k,jk⟩ := List.mem_iff_getElem?.mp (show (u,w) ∈ E from edge.mpr ⟨f,z,d⟩)
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp jk
  have lft : left k = u := by simp [left,W,List.getD_eq_getElem?_getD,jk]
  have rgt : right k = w := by simp [right,W,List.getD_eq_getElem?_getD,jk]
  have mono := q k (by omega)
  unfold D at mono
  rw [insert,insert,lft,rgt] at mono
  simpa only [pulled,embed,ite_true,ite_eq_right (Nat.ne_of_gt t)] using mono

theorem allPairs (a : 0 < n) (qs : List (Nat × Nat)) (sorted : ∀ p ∈ qs, p.1 < p.2)
    (v : L ≠ []) (G : Links X) : Lift n qs L G := by
  induction qs with
  | nil => exact trivialLift a v G
  | cons p qs ih =>
    obtain ⟨r,s⟩ := p
    obtain ⟨lt,b⟩ := List.forall_mem_cons.mp sorted
    obtain ⟨Y,M,F,w,g⟩ := ih b
    obtain ⟨Z,T,H,u,jc⟩ := one (G:=F) (r:=r) (s:=s) a w lt
    refine ⟨Z,T,H,u,?_⟩
    intro C d
    obtain ⟨p,cp,A,am,o⟩ := jc C d
    obtain ⟨q,cq,B,bm,y⟩ := g (pulled C p) (fun _ _ _ _ => d ..)
    refine ⟨fun i x => p i (q i x), ⟨fun i x e => cp.1 i _ (cq.1 i x e),?_⟩,
      fun i j => if i=r ∧ j=s then A i j else B i j,?_,?_⟩
    · intro i j e x t y w
      exact (cp.2 i j e _ (cq.1 i _ t) _ (cq.1 j _ w)).trans (cq.2 i j e x t y w)
    · intro i j; dsimp only; split
      · exact am _ _
      exact bm _ _
    intro i j m
    dsimp only
    split
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      intro x t z f e
      exact o i j List.mem_cons_self _ (cq.1 i _ t) _ (cq.1 j _ f) ((cq.2 i j lt x t z f).mpr e)
    next ne =>
      have h := (List.mem_cons.mp m).resolve_left (fun e => ne (Prod.mk.inj e))
      exact y i j h

end Partite

end
end TreeColors
