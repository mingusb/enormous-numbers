import ClockBasis
import ClockRules

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

abbrev Display := Signal.{16}
abbrev Layout := List Field.{16}

theorem basic {a : Display} (h : a ∈ basics) : a ∈ palette.seeds :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem single {a : Display} {l : List Display} (hl : l ∈ singles) (h : a ∈ l) :
    a ∈ palette.seeds :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten_of_mem hl h))

theorem double {a : Display} {l : List Display} {r : List (List Display)}
    (hr : r ∈ doubles) (hl : l ∈ r) (h : a ∈ l) : a ∈ palette.seeds :=
  List.mem_append_right _ (List.mem_flatten_of_mem (List.mem_flatten_of_mem hr hl) h)

theorem socket {a : Gate.{16}} {l : List Gate.{16}} {r : List (List Gate.{16})}
    (hr : r ∈ grid) (hl : l ∈ r) (h : a ∈ l) : a ∈ palette.gates :=
  List.mem_flatten_of_mem (List.mem_flatten_of_mem hr hl) h

variable {h n : Nat}

def opened.{i,j,l} {K : Kit.{max i (j+1)}} {I : Sort l} {s : I → List Field.{max i (j+1)}}
    {X : I → Sort j} (_ : Live.{max i (j+1),j+1,_} K s X h) :=
  extend.{max i (j+1),j,_} s X

theorem localInput.{i,j,l} {K : Kit.{max i (j+1)}} {I : Sort l} {s : I → List Field.{max i (j+1)}}
    {X : I → Sort j} (x : Live.{max i (j+1),j+1,_} K s X h) :
    Live.{max i (j+1),j,_} K (opened.{i,j,_} x) (fun t => t.2) 0 :=
  here.{max i (j+1),j,_} _ _ _

theorem liftInput.{i,j,k,l} {K : Kit.{max i j (k+1)}} {I : Sort l}
    {s : I → List Field.{max i j (k+1)}} {X : I → Sort k} {A : I → Sort j} {f : (t : I) → A t}
    (a : Live.{max i j (k+1),j,_} K s f n)
    (x : Live.{max i j (k+1),k+1,_} K s X h) :
    Live.{max i j (k+1),j,_} K (opened.{max i j (k+1),k,_} x) (fun t => f t.1) (n+1) :=
  Live.pull.{max i j (k+1),j,k,_} a X

end
end ReturnLaw.Clock
