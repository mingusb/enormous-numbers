import GalleryMove

namespace Galleries
open Classical
noncomputable section

open Exchanges (Office Test checks read Slot)
attribute [local irreducible] swatches backgrounds depth Exchanges.rounds Exchanges.lenses checks

def prints (n : Nat) (p : Test) :=
  printAt n (face (fun x => p (office x)))

def copies (n : Nat) (l : List Test) := ∀ p ∈ l, prints n p

theorem initial : copies 1 checks := by
  intro p b
  unfold checks at b
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp b
  rcases List.mem_append.mp e with s|s
  · obtain ⟨f,h,rfl⟩ := List.mem_map.mp s
    have z := tint (enlarge i) (everyLens f h)
    apply (identical.only z).sameAs
    intro x _
    exact (mailEq (x:=x.1 (enlarge i)) (y:=draw (f (recover x.2)))).symm.trans
      (by rw [mailDraw];rfl)
  obtain ⟨j,_,k⟩ := List.mem_flatMap.mp s
  rcases List.mem_cons.mp k with rfl|t
  · apply (identical.only (samples (enlarge i) (enlarge j))).sameAs
    exact fun _ _ => mailEq.symm
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp t
  apply (identical.only (overlay (enlarge i) (enlarge j) (enlarge m))).sameAs
  intro x y
  exact (mailEq (x:=x.1 (enlarge i)) (y:=Tile.lay (x.1 (enlarge j)) (x.1 (enlarge m)))).symm.trans
    (by rw [mail];rfl)

theorem agree {l : List Test} {n} (w : copies n l) (r : Office) :
    prints n (fun s => read l s = read l r) := by
  let F (p : Test) := if p r then face (fun x => p (office x))
    else negative (face (fun x => p (office x)))
  have a (p) (v : p ∈ l) : printAt n (F p) := by
    unfold F
    split
    · exact w _ v
    exact art.neg (w _ v)
  apply (art.every l F a).sameAs
  intro x y
  have b (p : Test) : F p x y ↔ (p (office x) ↔ p r) := by
    by_cases e : p r <;> simp [F,e,face,negative]
  constructor
  · intro h
    apply List.filter_congr
    intro p u
    exact decide_eq_decide.mpr ((b p).mp (h p u))
  exact fun h p v => (b p).mpr (Exchanges.readEq h v)

theorem chip {l : List Test} {n} (w : copies n l) (c : List Test) :
    prints n (fun s => read l s = c) := by
  by_cases e : ∃ r, read l r = c
  · obtain ⟨r,rfl⟩ := e
    exact agree w _
  apply art.sameAs (blank _ _)
  exact fun _ _ => ⟨False.elim,fun v => e ⟨_,v⟩⟩

end
end Galleries
