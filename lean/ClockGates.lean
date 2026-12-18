import ClockAccess

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

variable {m : Nat}

theorem makeSort.{i,j,k,l} {K : Kit.{max i (j+1) (k+1) ((imax j k)+1)}} {I : Sort l}
    {s : I → List Field.{max i (j+1) (k+1) ((imax j k)+1)}} {X : I → Sort j} {Y : (t : I) → X t → Sort k}
    (hg : prodGate.{i,j,k} ∈ K.gates)
    (hx : Live.{max i (j+1) (k+1) ((imax j k)+1),j+1,_} K s X m)
    (hy : Live.{max i (j+1) (k+1) ((imax j k)+1),k+1,_} K (extend.{max i (j+1) (k+1) ((imax j k)+1),j,_} s X) (fun t => Y t.1 t.2) m)
    : Live.{max i (j+1) (k+1) ((imax j k)+1),(imax j k)+1,_} K s (fun t => (a : X t) → Y t a) (m+1) := by
  obtain ⟨px,pxIn,pxEq⟩ := hx
  obtain ⟨py,pyIn,pyEq⟩ := hy
  refine ⟨prodGate.{i,j,k} px py px px,
    combine (List.mem_cons_of_mem _ hg) pxIn pyIn pxIn pxIn,fun t => ?_⟩
  rw [prodGate,wide.{i,j,k} (Y := Y t) (pxEq t) (fun a => pyEq ⟨t,a⟩)]

theorem makeFn.{i,j,k,l} {K : Kit.{max i (j+1) (k+1) ((imax j k)+1)}} {I : Sort l}
    {s : I → List Field.{max i (j+1) (k+1) ((imax j k)+1)}} {X : I → Sort j} {Y : (t : I) → X t → Sort k}
    (hg : fnGate.{i,j,k} ∈ K.gates)
    (hx : Live.{max i (j+1) (k+1) ((imax j k)+1),j+1,_} K s X m)
    (hy : Live.{max i (j+1) (k+1) ((imax j k)+1),k+1,_} K (extend.{max i (j+1) (k+1) ((imax j k)+1),j,_} s X) (fun t => Y t.1 t.2) m)
    {f : (t : I) → (a : X t) → Y t a}
    (hc : Live.{max i (j+1) (k+1) ((imax j k)+1),k,_} K (extend.{max i (j+1) (k+1) ((imax j k)+1),j,_} s X) (fun t => f t.1 t.2) m)
    : Live.{max i (j+1) (k+1) ((imax j k)+1),imax j k,_} K s f (m+1) := by
  obtain ⟨px,pxIn,pxEq⟩ := hx
  obtain ⟨py,pyIn,pyEq⟩ := hy
  obtain ⟨pc,pcIn,pcEq⟩ := hc
  refine ⟨fnGate.{i,j,k} px py pc px,
    combine (List.mem_cons_of_mem _ hg) pxIn pyIn pcIn pxIn,fun t => ?_⟩
  rw [fnGate,wide.{i,j,k} (Y := Y t) (pxEq t) (fun a => pyEq ⟨t,a⟩)]
  have h : ∃ g : (a : X t) → Y t a, ∀ a, light.{max i (j+1) (k+1) ((imax j k)+1),k} (g a) =
      pc (light.{max i (j+1) (k+1) ((imax j k)+1),j} a :: s t) := ⟨f t,fun a => (pcEq ⟨t,a⟩).symm⟩
  rw [dite_eq_left h]
  have e : choose h = f t := funext fun a => inject ((choose_spec h a).trans (pcEq ⟨t,a⟩))
  rw [e]

theorem makeApp.{i,j,k,l} {K : Kit.{max i (j+1) (k+1) ((imax j k)+1)}} {I : Sort l}
    {s : I → List Field.{max i (j+1) (k+1) ((imax j k)+1)}} {X : I → Sort j} {Y : (t : I) → X t → Sort k}
    (hg : feedGate.{i,j,k} ∈ K.gates)
    (hx : Live.{max i (j+1) (k+1) ((imax j k)+1),j+1,_} K s X m)
    (hy : Live.{max i (j+1) (k+1) ((imax j k)+1),k+1,_} K (extend.{max i (j+1) (k+1) ((imax j k)+1),j,_} s X) (fun t => Y t.1 t.2) m)
    {f : (t : I) → (a : X t) → Y t a} {x : (t : I) → X t}
    (hc : Live.{max i (j+1) (k+1) ((imax j k)+1),imax j k,_} K s f m) (hd : Live.{max i (j+1) (k+1) ((imax j k)+1),j,_} K s x m)
    : Live.{max i (j+1) (k+1) ((imax j k)+1),k,_} K s (fun t => f t (x t)) (m+1) := by
  obtain ⟨px,pxIn,pxEq⟩ := hx
  obtain ⟨py,pyIn,pyEq⟩ := hy
  obtain ⟨pc,pcIn,pcEq⟩ := hc
  obtain ⟨pd,pdIn,pdEq⟩ := hd
  refine ⟨feedGate.{i,j,k} px py pc pd,
    combine (List.mem_cons_of_mem _ hg) pxIn pyIn pcIn pdIn,fun t => ?_⟩
  rw [feedGate,wide.{i,j,k} (Y := Y t) (pxEq t) (fun a => pyEq ⟨t,a⟩)]
  rw [pcEq, seen, pdEq, seen]

end
end ReturnLaw.Clock
