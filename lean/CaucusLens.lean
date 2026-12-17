import CaucusRegister

namespace Caucus
open Classical
noncomputable section

open Tickets (Address Display Digits Valuation Payload values sky)

theorem table.{i} {g : Valuation → Digits.{i}} {k : Form → Page.{i}}
    (e : ∀ z, g (project z) = readPage (k z))
    {u w : Gift.{i} → Address} {t : Type i → Address}
    {r a : Gift.{i} → Dossier} {q : Type i → Dossier}
    (f : ∀ x, convert (u x) = r x) (b : ∀ x, convert (t x) = q x)
    (d : ∀ x, convert (w x) = a x) :
    contains (values g u t w) (lens (printed r q a) 31 k) := by
  intro y h
  simp only [values,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply indexed _ _ 0 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 1 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 18 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 21 (by decide); intro z; rw [e]; exact d _
  · apply indexed _ _ 3 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 20 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 2 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 5 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 4 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 6 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 7 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 10 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 11 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 16 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 14 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 12 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 8 (by decide); intro z; rw [e]; exact f _

theorem upward.{i,j} {g : Valuation → Digits.{i}} {k : Form → Page.{i}}
    (e : ∀ z, g (project z) = readPage (k z))
    {u : Gift.{max i j} → Address} {t : Type (max i j) → Address}
    {r : Gift.{max i j} → Dossier} {q : Type (max i j) → Dossier}
    (f : ∀ x, convert (u x) = r x) (b : ∀ x, convert (t x) = q x) :
    contains (sky.{i,j} g u t) (lens (printHigh.{i,j} r q) 21 k) := by
  intro y h
  simp only [sky,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · apply indexed _ _ 0 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 10 (by decide); intro z; rw [e]; exact b _

theorem inventory : contains Tickets.cards fields := by
  unfold Tickets.cards Tickets.deck0 Tickets.deck1 Tickets.deck2 Tickets.deck3
    fields catalogA catalogB catalogC catalogD
  refine ((((numerical.add official).add ?_).add ?_).add ?_).add ?_
  all_goals
    repeat' apply contains.add
    all_goals
      first
      | exact table (fun _ => rfl) (fun _ => leaf _ _) (fun _ => leaf _ _) (fun _ => leaf _ _)
      | exact upward (fun _ => rfl) (fun _ => leaf _ _) (fun _ => leaf _ _)

end
end Caucus
