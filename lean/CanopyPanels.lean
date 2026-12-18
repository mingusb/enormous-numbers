import CanopySoundings

namespace Canopy
open Classical
noncomputable section

universe u v
variable {X : Type u} {Y : Type v}
variable {p : Gauge X} {l : Panel X} {x y x' y' : X}

theorem kept (l : List X) (b : X → Bool) : l.filter b ∈ selections l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons a s ih =>
    rw [selections,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    exact List.mem_append_left _ ih

theorem pairing {x : X} {y : Y} {a b} (s : x ∈ a) (t : y ∈ b) : (x,y) ∈ cross a b :=
  List.mem_flatMap.mpr ⟨x,s,List.mem_map.mpr ⟨y,t,rfl⟩⟩

theorem covered (l : Panel X) (x y) : readout l x y ∈ cards l :=
  pairing (kept _ _) (kept _ _)

theorem swapped (h : readout l x y = readout l x' y') :
    readout l y x = readout l y' x' := congrArg Prod.swap h

theorem detects (h : readout l x y = readout l x' y') (b : p ∈ l) :
    p x y ↔ p x' y' := by
  have t := congrArg (fun f => p ∈ f.1) h
  simpa only [readout,List.mem_filter,b,true_and,decide_eq_true_eq,eq_iff_iff] using t

theorem preserve {l' : Panel X} (h : readout (l++l') x y = readout (l++l') x' y') :
    readout l x y = readout l x' y' := by
  refine Prod.ext ?_ ?_
  · exact List.filter_congr fun q e => by
      exact decide_eq_decide.mpr (detects h (List.mem_append_left _ e))
  · exact List.filter_congr fun q e => by
      exact decide_eq_decide.mpr (detects (swapped h) (List.mem_append_left _ e))

theorem noCycle {r : X → X → Prop} (h : Acc r x) : ¬r x x := by
  induction h with
  | intro a _ ih => exact fun p => ih a p p

def testPair (l : Panel X) (a b : Reading X) :=
  (plugs l).filter fun s => decide (s.1 = a ∧ s.2.1 = b)

theorem probePath (l : Panel X) (a b) (x y z t) :
    path l (testPair l a b) x y z t ↔ readout l x z = a ∧ readout l z y = b := by
  have k : (readout l x z,readout l z y,readout l z t) ∈ plugs l :=
    pairing (covered _ _ _) (pairing (covered _ _ _) (covered _ _ _))
  simp only [path,testPair,List.mem_filter,k,true_and,decide_eq_true_eq]

theorem pairWorks (l : Panel X) (a b) (x y) :
    sound l (testPair l a b) x y ↔ ¬∃ z, readout l x z = a ∧ readout l z y = b := by
  constructor
  · rintro h ⟨z,t⟩
    exact noCycle (Acc.inv h ((probePath _ _ _ _ _ _ _).mpr t))
      ((probePath _ _ _ _ _ _ _).mpr t)
  intro h
  exact Acc.intro x fun z e => False.elim (h ⟨z,(probePath _ _ _ _ _ _ _).mp e⟩)

theorem betweenSites {n} (h : readout (survey l (n+1)) x y = readout (survey l (n+1)) x' y')
    (z : X) : ∃ z', readout (survey l n) x z = readout (survey l n) x' z' ∧
                    readout (survey l n) z y = readout (survey l n) z' y' := by
  let s := survey l n
  have e : sound s (testPair s (readout s x z) (readout s z y)) ∈ survey l (n+1) := by
    rw [survey]
    exact List.mem_append_right _ (List.mem_map_of_mem (kept _ _))
  have t := detects h e
  rw [pairWorks,pairWorks] at t
  apply Classical.byContradiction
  intro d
  exact t.mpr (fun ⟨v,a,b⟩ => d ⟨v,a.symm,b.symm⟩) ⟨z,rfl,rfl⟩

end
end Canopy
