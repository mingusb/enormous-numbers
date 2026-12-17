import GalleryTwo

/-! Combine both images through one intermediate image. Its first tile
comes from the left and all its other tiles come from the right. -/

namespace Galleries
open Classical
noncomputable section

open Exchanges (Office Test rounds tests hue read start address rear front)
attribute [local irreducible] swatches backgrounds depth rounds Exchanges.lenses Exchanges.checks Parity.depth

abbrev layers := 1+2*rounds

theorem saturated {p : Test}
    (e : ∀ x y, hue rounds x = hue rounds y → (p x ↔ p y)) : prints layers p := by
  let colours := (Exchanges.sublists (tests rounds)).filter
    (fun c => decide (∃ x, hue rounds x = c ∧ p x))
  have a := art.every colours
    (fun c => negative (face (fun x => hue rounds (office x) = c)))
    (l:=backgrounds) (n:=layers) (fun c _ => art.neg (chip (layoutTests _) c))
  apply a.neg.sameAs
  intro x z
  change (¬∀ c ∈ colours, ¬ hue rounds (office x) = c) ↔ p (office x)
  constructor
  · intro b
    apply Classical.byContradiction
    intro u
    apply b
    intro c h q
    obtain ⟨y,r,v⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    exact u ((e _ _ (q.trans r.symm)).mpr v)
  intro y w
  apply w _ _ rfl
  exact List.mem_filter.mpr ⟨Exchanges.keepRead _ _,decide_eq_true ⟨_,rfl,y⟩⟩

theorem asStart (i) : office (solid i) = start i := rfl

def signal (g : Locks.Gate) : Test :=
  fun s => Exchanges.linked g (Exchanges.showAt front s)

theorem forge {g} (a : Spectrum.binary g) : prints layers (signal g) :=
  saturated fun _ _ h => Exchanges.translation (Exchanges.circuit a) front Exchanges.frontOk _ _
    (Exchanges.earlier h (Nat.le_trans (Nat.le_add_right _ 18) Exchanges.allowance))

theorem mixed {g : Locks.Gate} {x : Image} {i j}
    (a : (solid i).1 0 = x.1 0)
    (b : ∀ k, k ≠ 0 → x.1 k = (solid j).1 k) :
    signal g (office x) ↔ g i j := by
  have u : (office x).slot 0 = address i := by
    change mail (x.1 0) = _
    rw [← a];rfl
  have v (k) : (Exchanges.showAt rear (office x)).1 k = Parity.natKey j := by
    have r : enlarge (rear k) ≠ 0 := fun h =>
      Nat.succ_ne_zero _ (congrArg (fun m : Space => m.val) h)
    change Exchanges.send (mail (x.1 (enlarge (rear k)))) = _
    rw [b _ r]
    exact Exchanges.parcelKey j
  have w := Exchanges.rearSlot v
  have p := Caucus.result (g:=g) (Exchanges.frontSlot u) w
  exact ⟨fun t => p.mp t.2,fun t => ⟨⟨_,w⟩,p.mpr t⟩⟩

def pair (g : Locks.Gate) : Plot Image :=
  join (pixel 0 0) (meet (face (fun x => signal g (office x)))
    (fun x y => ∀ k, k ≠ 0 → x.1 k = y.1 k))

theorem printed {g} (a : Spectrum.binary g) : printAt (layers+1) (pair g) :=
  ((samples _ _).pad (Nat.zero_le _)).via
    (art.take (forge a) ((across _).pad (Nat.zero_le _)))

theorem answer {g} (i j) : pair g (solid i) (solid j) ↔ g i j := by
  constructor
  · rintro ⟨x,a,t,b⟩
    exact (mixed a b).mp t
  intro z
  let x : Image := (fun k => if k = 0 then grey i else grey j,clear)
  have a : (solid i).1 0 = x.1 0 := rfl
  have b : ∀ k, k ≠ 0 → x.1 k = (solid j).1 k := fun k h => by simp [x,solid,h]
  exact ⟨x,a,(mixed a b).mpr z,b⟩

end
end Galleries
