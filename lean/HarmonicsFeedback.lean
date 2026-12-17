import HarmonicsCalls

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}

abbrev Flag := fixedAt Prop
abbrev Clock := fixedAt Nat
abbrev Flagged (I : Sorts.{u}) [Pass I] (p : ∀ Y, I Y → Prop) :=
  Fed (I:=I) (F:=Flag) p

theorem stockFeedback {i j} {p : Link (tensor i j) flag}
    {f : Link i j} (s : stocked ⟨tensor i j,flag,p⟩ n)
    (h : ∀ Y x y, (p Y (x,y)).down ↔ f Y x = y) :
    stocked ⟨i,j,f⟩ (n+1) := by
  have t : stable p := fun Y v => ⟨f Y v,(h _ _ _).mpr rfl,fun y => (h _ _ y).mp⟩
  have e : (fun Y v => choose (t Y v)) = f :=
    funext fun Y => funext fun v => ((h Y v _).mp (choose_spec (t Y v)).1).symm
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,s,?_⟩)))
  rw [feedback,dite_eq_left t]
  exact List.mem_singleton.mpr (congrArg (Box.mk i j) e.symm)

theorem Form.solves {p : ∀ Y, I Y × F Y → Prop} {a : ∀ Y, I Y → F Y}
    (_ : Form F m) (s : Flagged (bundle I F) p n)
    (e : ∀ Y i y, p Y (i,y) ↔ a Y i = y) :
    Fed (I:=I) (F:=F) a (n+1) := by
  apply stockFeedback (i:=jack I) (j:=jack F) s
  intro Y x y
  change p Y (raw I Y x,raw F Y y) ↔ code F Y (a Y (raw I Y x)) = y
  rw [e]
  constructor
  · intro h
    rw [h]
    exact Pass.forth Y y
  intro h
  rw [← h]
  exact (Pass.back _ _).symm

theorem Fed.is {z : ∀ Y, I Y → F Y} (s : Fed (I:=I) (F:=F) x n)
    (t : Fed (I:=I) (F:=F) z m) :
    Flagged I (fun Y i => x Y i = z Y i) (max n m + 2) := by
  have q := available.equip (j:=jack F) s.dst (b:=equal (jack F)) (by simp)
  have r := stockSeq (s.pair t) q
  have c (Y) (a b : F Y) : (code F Y a = code F Y b) = (a = b) := by
    apply propext
    exact ⟨fun v => by simpa only [code,Pass.back] using congrArg (raw F Y) v,congrArg _⟩
  change stocked ⟨jack I,.flag,fun Y i => ULift.up
    (code F Y (x Y (raw I Y i)) = code F Y (z Y (raw I Y i)))⟩ _ at r
  simp only [c] at r
  exact r.grow (by omega)

end
end Harmonics
