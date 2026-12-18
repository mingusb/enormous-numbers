import ClockSockets
import ClockLiterals
import ClockCases

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

namespace Chart

def bare : Layout → Layout := id

theorem adapt.{i,j,l} {K : Kit.{max i j}} {I : Sort l} {h : Nat}
    {A : List Field.{max i j} → Sort j} {f : (t : List Field.{max i j}) → A t}
    (hf : Live.{i,j,_} K id f h) (s : I → List Field.{max i j}) :
    Live.{i,j,_} K s (fun t => f (s t)) h := by
  obtain ⟨a,ha,eq⟩ := hf
  exact ⟨a,ha,fun t => eq (s t)⟩

theorem mark.{i,j,l} {K : Kit.{max i j}} {I : Sort l}
    {s : I → List Field.{max i j}}
    {A : I → Sort j} {f : (t : I) → A t} (n : Nat) (h : Live.{i,j,l} K s f n) :
    Live.{i,j,l} K s f n := h

def Listed (op : Dovetail.Code.Op) : Prop :=
  (∃ (A : Type) (x : A), Known.{16,1} palette x 64 ∧ op = Dovetail.Code.post.{0} x) ∨
  (∃ (A : Type 9) (x : A), Known.{16,10} palette x 64 ∧ op = Dovetail.Code.post.{9} x)

def Inventory (xs : List Dovetail.Code.Op) : Prop := ∀ o ∈ xs, Listed o

theorem low {A : Type} {a : A} (h : Known.{16,1} palette a 64) :
    Listed (Dovetail.Code.post.{0} a) := .inl ⟨A,a,h,rfl⟩

theorem high {A : Type 9} {a : A} (h : Known.{16,10} palette a 64) :
    Listed (Dovetail.Code.post.{9} a) := .inr ⟨A,a,h,rfl⟩

theorem give {x : Dovetail.Code.Op} {xs} (hx : Listed x) (h : Inventory xs) :
    Inventory (x :: xs) := by
  intro o w
  rcases List.mem_cons.mp w with rfl|r
  · exact hx
  · exact h o r

theorem done : Inventory [] := by intro o h; cases h

theorem assemble {xs : List Dovetail.Code.Op} (k : Nat)
    (ha : Inventory (xs.take k)) (hb : Inventory (xs.drop k)) : Inventory xs := by
  intro o h
  rw [← List.take_append_drop k xs] at h
  exact (List.mem_append.mp h).elim (ha o) (hb o)

theorem continueAt {xs : List Dovetail.Code.Op} (i k : Nat)
    (ha : Inventory ((xs.drop i).take k))
    (hb : Inventory (xs.drop (i+k))) : Inventory (xs.drop i) := by
  apply assemble k ha
  rwa [List.drop_drop]

end Chart

end
end ReturnLaw.Clock
