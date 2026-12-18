import DovetailCover

namespace Dovetail

theorem fair (r : Nat) :
    round r = (roster r).map fun p => (p,run p (r-p.cost)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [round,ih,roster,List.map_append,List.map_append,List.map_map,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro p hp
      have a := (memRoster.mp hp).2
      rw [show r+1-p.cost = r-p.cost+1 by omega]
      rfl
    · apply List.map_congr_left
      intro p hp
      have a := (memBatch.mp hp).2
      rw [show r+1-p.cost = 1 by omega]
      rfl

theorem observations (r : Nat) :
    flags r = (roster r).map (fun p => (run p (r-p.cost)).isNone) := by
  rw [flags,fair,List.map_map]
  rfl

theorem fixedIndex {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    (roster r).idxOf p = address p := by
  induction c with
  | refl => rfl
  | @step s c ih => rw [roster,List.idxOf_append,ite_eq_left (memRoster.mpr ⟨h,c⟩),ih]

theorem seat {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    address p < (roster r).length := by
  rw [← fixedIndex h c]
  exact List.idxOf_lt_length_of_mem (memRoster.mpr ⟨h,c⟩)

theorem observed {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    (flags r)[address p]? = some (run p (r-p.cost)).isNone := by
  have e : p ∈ roster r := memRoster.mpr ⟨h,c⟩
  have l := List.idxOf_lt_length_of_mem e
  rw [observations,← fixedIndex h c,List.getElem?_map,List.getElem?_eq_getElem l,
    List.getElem_idxOf l]
  rfl

theorem addresses {p q : Job} (u : p.valid) (v : q.valid)
    (e : address p = address q) : p = q := by
  let n := max p.cost q.cost + 1
  have a : p.cost < n := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have b : q.cost < n := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  rw [← fixedIndex u a,← fixedIndex v b] at e
  have hf := List.getElem_idxOf (List.idxOf_lt_length_of_mem
    (memRoster.mpr ⟨u,a⟩))
  have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem
    (memRoster.mpr ⟨v,b⟩))
  have eq := congrArg (fun i => (roster n)[i]?) e
  simp only [List.getElem?_eq_getElem
    (List.idxOf_lt_length_of_mem (memRoster.mpr ⟨u,a⟩)),
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (memRoster.mpr ⟨v,b⟩)),
    hf,hg,Option.some.injEq] at eq
  exact eq

end Dovetail
