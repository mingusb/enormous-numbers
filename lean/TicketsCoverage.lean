import TicketsPanel

namespace Tickets
open Classical
noncomputable section

universe u
open Bindery (Energy Spin)

def observed (l : List Energy) := ∀ f ∈ l, measured f 0

theorem models.sufficient {A : Type u} {l : List (A → Spin)} (d : models l) (o : A) :
    observed (Bindery.sheet l) := by
  intro v h
  obtain ⟨f,x,g⟩ := List.mem_flatMap.mp h
  obtain ⟨q,y,r⟩ := List.mem_flatMap.mp g
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp r
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact fun p _ _ _ h => Nat.le_antisymm (d.less o x y i j p h.back) (d.less o x y i j p h)

theorem observed.both {l r} (h : observed l) (q : observed r) : observed (l++r) :=
  fun _ m => (List.mem_append.mp m).elim (h _) (q _)

def has (d : List Display) := d ⊆ cards
theorem has.left {l r} (h : has (l++r)) : has l := fun _ u => h (List.mem_append_left _ u)
theorem has.right {l r} (h : has (l++r)) : has r := fun _ u => h (List.mem_append_right _ u)
theorem allCards : has cards := fun _ h => h

theorem early : has initial := allCards.left.left.left.left
theorem slot0 : has deck0 := allCards.left.left.left.right
theorem slot1 : has deck1 := allCards.left.left.right
theorem slot2 : has deck2 := allCards.left.right
theorem slot3 : has deck3 := allCards.right

theorem keep {f l} (a : f ∈ l) : f ∈ doubles l := List.mem_append_left _ a
theorem combine {f g : Display} {l} (a : f ∈ l) (b : g ∈ l) :
    (fun t => paste (f t) (g t)) ∈ doubles l :=
  List.mem_append_right _ <| List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,rfl⟩⟩

theorem single {f} (h : f ∈ cards) : enters f := keep (keep h)

theorem join {f g : Valuation → Spin} (h : (fun t => write (f t)) ∈ cards)
    (k : (fun t => write (g t)) ∈ cards) :
    enters (fun t => write (Bindery.join (f t) (g t))) := by
  simp only [writeJoin]
  exact keep (combine h k)

theorem triple {f g h : Valuation → Spin} (u : (fun t => write (f t)) ∈ cards)
    (v : (fun t => write (g t)) ∈ cards) (w : (fun t => write (h t)) ∈ cards) :
    enters (fun t => write (Bindery.join (f t) (Bindery.join (g t) (h t)))) := by
  simp only [writeJoin]
  exact combine (keep u) (combine v w)

end
end Tickets
