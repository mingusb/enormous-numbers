import ClockGates

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

variable {m n p q : Nat}

def Known.{i,j} (K : Kit.{max i j}) {A : Sort j} (a : A) (h : Nat) :=
  Live.{i,j,_} K id (fun _ => a) h

theorem Known.use.{i,j,l} {K : Kit.{max i j}} {A : Sort j} {a : A}
    (h : Known.{i,j} K a m) {I : Sort l} (s : I → List Field.{max i j}) :
    Live.{i,j,_} K s (fun _ => a) m := by
  obtain ⟨z,hz,eq⟩ := h
  exact ⟨z,hz,fun t => eq (s t)⟩

theorem Known.up.{i,j} {K : Kit.{max i j}} {A : Sort j} {a : A}
    (h : Known.{i,j} K a m) (le : m ≤ n) : Known.{i,j} K a n := Live.up h le

theorem Known.ofSeed.{i,j} {K : Kit.{max i j}} {A : Sort j} {a : A}
    (h : constant.{i,j} a ∈ K.seeds) : Known.{i,j} K a 0 := seed id h

theorem Known.change.{i,j} {K : Kit.{max i j}} {A : Sort j} {a b : A}
    (h : Known.{i,j} K a m) (he : a = b) : Known.{i,j} K b m := he ▸ h

theorem Known.clock {x : Nat} {K : Kit.{16}} (h : Known.{16,1} K x m) (le : m ≤ n) :
    x ∈ lengths K n := by
  obtain ⟨z,hz,eq⟩ := h.up le
  have hx : ∃ a : Nat, light.{16,1} a = z [] := ⟨x,(eq []).symm⟩
  refine List.mem_map.mpr ⟨z,hz,?_⟩
  rw [duration, dite_eq_left hx]
  exact inject ((choose_spec hx).trans (eq []))

theorem piRule.{i,j,k,l} {K : Kit.{max i (j+1) (k+1) ((imax j k)+1)}} {I : Sort l}
    {s : I → List Field.{max i (j+1) (k+1) ((imax j k)+1)}} {X : I → Sort j} {Y : ((t : I) ×' X t) → Sort k}
    (hg : prodGate.{i,j,k} ∈ K.gates)
    (hx : Live.{max i (j+1) (k+1) ((imax j k)+1),j+1,_} K s X m)
    (hy : Live.{max i (j+1) (k+1) ((imax j k)+1),k+1,_} K (extend.{max i (j+1) (k+1) ((imax j k)+1),j,_} s X) Y n) :
    Live.{max i (j+1) (k+1) ((imax j k)+1),(imax j k)+1,_} K s (fun t => (a : X t) → Y ⟨t,a⟩) (max m n + 1) :=
  makeSort.{i,j,k,l} (Y := fun t a => Y ⟨t,a⟩) hg (hx.up (Nat.le_max_left _ _)) (hy.up (Nat.le_max_right _ _))

theorem bindRule.{i,j,k,l} {K : Kit.{max i (j+1) (k+1) ((imax j k)+1)}} {I : Sort l}
    {s : I → List Field.{max i (j+1) (k+1) ((imax j k)+1)}} {X : I → Sort j} {Y : ((t : I) ×' X t) → Sort k}
    (hg : fnGate.{i,j,k} ∈ K.gates)
    (hx : Live.{max i (j+1) (k+1) ((imax j k)+1),j+1,_} K s X m)
    (hy : Live.{max i (j+1) (k+1) ((imax j k)+1),k+1,_} K (extend.{max i (j+1) (k+1) ((imax j k)+1),j,_} s X) Y n)
    {c : (t : (t : I) ×' X t) → Y t}
    (hc : Live.{max i (j+1) (k+1) ((imax j k)+1),k,_} K (extend.{max i (j+1) (k+1) ((imax j k)+1),j,_} s X) c p) :
    Live.{max i (j+1) (k+1) ((imax j k)+1),imax j k,_} K s (fun t (a : X t) => c ⟨t,a⟩) (max (max m n) p + 1) :=
  makeFn.{i,j,k,l} (Y := fun t a => Y ⟨t,a⟩) (f := fun t a => c ⟨t,a⟩) hg
    (hx.up (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    (hy.up (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) (hc.up (Nat.le_max_right _ _))

theorem appRule.{i,j,k,l} {K : Kit.{max i (j+1) (k+1) ((imax j k)+1)}} {I : Sort l}
    {s : I → List Field.{max i (j+1) (k+1) ((imax j k)+1)}} {X : I → Sort j} {Y : ((t : I) ×' X t) → Sort k}
    (hg : feedGate.{i,j,k} ∈ K.gates)
    (hx : Live.{max i (j+1) (k+1) ((imax j k)+1),j+1,_} K s X m)
    (hy : Live.{max i (j+1) (k+1) ((imax j k)+1),k+1,_} K (extend.{max i (j+1) (k+1) ((imax j k)+1),j,_} s X) Y n)
    {f : (t : I) → (a : X t) → Y ⟨t,a⟩} {x : (t : I) → X t}
    (hc : Live.{max i (j+1) (k+1) ((imax j k)+1),imax j k,_} K s f p) (hd : Live.{max i (j+1) (k+1) ((imax j k)+1),j,_} K s x q) :
    Live.{max i (j+1) (k+1) ((imax j k)+1),k,_} K s (fun t => f t (x t)) (max (max m n) (max p q) + 1) :=
  makeApp.{i,j,k,l} (Y := fun t a => Y ⟨t,a⟩) hg
    (hx.up (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    (hy.up (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
    (hc.up (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (hd.up (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

end
end ReturnLaw.Clock
