import TicketsTables

namespace Tickets
open Classical
noncomputable section

open Bindery (Spin)

theorem lifts.{i,j} {k : Valuation → Digits.{i}} {a b : Payload.{i} → Spin}
    {t : Type i → Spin} (q : onto k) (h : supplies k a t b)
    (x : Payload.{max i j} → Spin) (y : Type (max i j) → Spin)
    (r : has (sky.{i,j} k (write ∘ x) (write ∘ y))) :
    observed (Bindery.view.{i,j} a t x y) := by
  unfold Bindery.view
  refine .both (models.sufficient ?_ (k blank).x) (models.sufficient ?_ (k blank).first)
  · refine ⟨_,q.item,?_⟩
    intro f m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact single (h List.mem_cons_self)
    exact single (r List.mem_cons_self)
  refine ⟨_,q.first,?_⟩
  intro f m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · apply single
    apply h
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  exact single (r (List.mem_cons_of_mem _ List.mem_cons_self))

theorem glyphAt0 : write ∘ Bindery.spot0 = glyph0 := funext fun _ => leaf _ _
theorem kindAt0 : write ∘ Bindery.tag0 = kind0 := funext fun _ => leaf _ _
theorem given0 : supplies Valuation.u Bindery.spot0 Bindery.tag0
    (fun x => Bindery.spot1 (Bindery.unitOf x)) := by
  unfold supplies
  rw [glyphAt0,kindAt0,show write ∘ (fun x : Payload.{0} => Bindery.spot1 (Bindery.unitOf x)) =
    (fun x => glyph1 (wrap x)) from funext fun _ => leaf _ _]
  exact slot0.left.left.left.left

theorem glyphAt1 : write ∘ Bindery.spot1 = glyph1 := funext fun _ => leaf _ _
theorem kindAt1 : write ∘ Bindery.tag1 = kind1 := funext fun _ => leaf _ _
theorem given1 : supplies Valuation.v Bindery.spot1 Bindery.tag1
    (fun x => Bindery.spot2 (Bindery.unitOf x)) := by
  unfold supplies
  rw [glyphAt1,kindAt1,show write ∘ (fun x : Payload.{1} => Bindery.spot2 (Bindery.unitOf x)) =
    (fun x => glyph2 (wrap x)) from funext fun _ => leaf _ _]
  exact slot1.left.left.left

theorem glyphAt2 : write ∘ Bindery.spot2 = glyph2 := funext fun _ => leaf _ _
theorem kindAt2 : write ∘ Bindery.tag2 = kind2 := funext fun _ => leaf _ _
theorem given2 : supplies Valuation.w Bindery.spot2 Bindery.tag2
    (fun x => Bindery.spot3 (Bindery.unitOf x)) := by
  unfold supplies
  rw [glyphAt2,kindAt2,show write ∘ (fun x : Payload.{2} => Bindery.spot3 (Bindery.unitOf x)) =
    (fun x => glyph3 (wrap x)) from funext fun _ => leaf _ _]
  exact slot2.left.left

theorem glyphAt3 : write ∘ Bindery.spot3 = glyph3 := funext fun _ => leaf _ _
theorem kindAt3 : write ∘ Bindery.tag3 = kind3 := funext fun _ => leaf _ _
theorem given3 : supplies Valuation.z Bindery.spot3 Bindery.tag3
    Bindery.top := by
  unfold supplies
  rw [glyphAt3,kindAt3,show write ∘ (Bindery.top (A:=Payload.{3})) =
    glyph4 from funext fun _ => leaf _ _]
  exact slot3.left

end
end Tickets
