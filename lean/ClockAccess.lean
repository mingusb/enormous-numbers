import ClockNetwork
import ClockRead

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

variable {K : Kit.{u}} {a b c d : Signal.{u}} {g : Gate.{u}} {m n : Nat}

theorem grow (h : a ∈ network K m) : a ∈ network K (m+1) := by
  rw [network]; exact List.mem_append_left _ h

theorem hold (h : a ∈ network K m) (mn : m ≤ n) : a ∈ network K n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le mn
  clear mn
  induction k with
  | zero => exact h
  | succ k ih => exact grow ih

theorem combine (hg : g ∈ advance :: K.gates)
    (ha : a ∈ network K m) (hb : b ∈ network K m)
    (hc : c ∈ network K m) (hd : d ∈ network K m) :
    g a b c d ∈ network K (m+1) := by
  rw [network]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hg,
    List.mem_flatMap.mpr ⟨_,ha,List.mem_flatMap.mpr ⟨_,hb,
      List.mem_flatMap.mpr ⟨_,hc,List.mem_map_of_mem hd⟩⟩⟩⟩)

def Live.{i,j,l} (K : Kit.{max i j}) {I : Sort l} (s : I → List Field.{max i j})
    {A : I → Sort j} (f : (t : I) → A t) (n : Nat) : Prop :=
  ∃ a ∈ network K n, ∀ t, a (s t) = light.{i,j} (f t)

def extend.{i,j,l} {I : Sort l} (s : I → List Field.{max i j}) (X : I → Sort j) :
    ((t : I) ×' X t) → List Field.{max i j} :=
  fun t => light.{i,j} t.2 :: s t.1

theorem seed.{i,j,l} {K : Kit.{max i j}} {I : Sort l} (s : I → List Field.{max i j})
    {A : Sort j} {a : A} (ha : constant.{i,j} a ∈ K.seeds) :
    Live.{i,j,l} K s (fun _ => a) 0 :=
  ⟨_,List.mem_cons_of_mem _ ha,fun _ => rfl⟩

theorem here.{i,j,l} (K : Kit.{max i j}) {I : Sort l} (s : I → List Field.{max i j})
    (X : I → Sort j) :
    Live.{i,j,_} K (extend.{i,j,l} s X) (fun t => t.2) 0 :=
  ⟨tip,List.mem_cons_self,fun _ => rfl⟩

theorem Live.up.{i,j,l} {K : Kit.{max i j}} {I : Sort l} {s : I → List Field.{max i j}}
    {A : I → Sort j} {f : (t : I) → A t} (h : Live.{i,j,l} K s f m)
    (e : m ≤ n) : Live.{i,j,l} K s f n := by
  obtain ⟨a,ha,r⟩ := h
  exact ⟨a,hold ha e,r⟩

theorem Live.pull.{i,j,k,l} {K : Kit.{max i j k}} {I : Sort l} {s : I → List Field.{max i j k}}
    {A : I → Sort j} {f : (t : I) → A t} (h : Live.{max i j k,j,l} K s f m)
    (X : I → Sort k) :
    Live.{max i j k,j,_} K (extend.{max i j k,k,l} s X) (fun t => f t.1) (m+1) := by
  obtain ⟨a,ha,r⟩ := h
  exact ⟨advance a a a a,combine List.mem_cons_self ha ha ha ha,fun t => r t.1⟩

theorem Live.snap.{i,j,l} {K : Kit.{max i j}} {I : Sort l} {s : I → List Field.{max i j}}
    {A : I → Sort j} {f g : (t : I) → A t} (h : Live.{i,j,l} K s f m)
    (e : ∀ t, f t = g t) : Live.{i,j,l} K s g m := funext e ▸ h

end
end ReturnLaw.Clock
