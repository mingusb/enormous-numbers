import ExchangeFinite

namespace Exchanges
open Classical
noncomputable section

attribute [local irreducible] rounds lenses checks

variable {x y : Office} {n k : Nat}

theorem readEq {l : List Test} (e : read l x = read l y) {f} (b : f ∈ l) :
    f x ↔ f y := by
  have a : f ∈ read l x ↔ f ∈ read l y := by rw [e]
  simpa [read,b] using a

theorem previous (e : hue (n+1) x = hue (n+1) y) : hue n x = hue n y := by
  apply List.filter_congr
  intro f h
  simp only [decide_eq_decide]
  exact readEq (l:=refine (tests n)) e (List.mem_append_left _ h)

theorem earlier (e : hue k x = hue k y) (a : n ≤ k) : hue n x = hue n y := by
  induction a with
  | refl => exact e
  | step _ ih => exact ih (previous e)

theorem step (e : hue (n+1) x = hue (n+1) y) {d : Direction} {z}
    (h : move d x z) : ∃ t, move d y t ∧ hue n z = hue n t := by
  let f : Test := fun s => ∃ t, hits (tests n) (hue n z) d s t
  have b : d ∈ none :: slots.map some := by
    cases d with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have u : f ∈ refine (tests n) := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,b,List.mem_flatMap.mpr ⟨_,keepRead (tests n) z,
      List.mem_cons_self⟩⟩)
  obtain ⟨t,v,w⟩ := (readEq e u).mp ⟨z,h,rfl⟩
  exact ⟨t,v,w.symm⟩

theorem initial (e : hue n x = hue n y) {f} (h : f ∈ checks) : f x ↔ f y :=
  readEq (l:=checks) (earlier e (Nat.zero_le n)) h

end
end Exchanges
