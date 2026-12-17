import ColorStake

namespace TreeColors
noncomputable section
namespace Incidence
open Vectors

abbrev Board (d : Nat) := Vec (2^d)
inductive Vertex
  | port (i : Nat)
  | copy (mask number : Nat)
open Vertex

def allowed {d} (v : Board d) : Vertex → Prop
  | port i => i < d
  | copy a k => ∃ e : a < 2^d, k < v ⟨a,e⟩

def link : Vertex → Vertex → Prop
  | port i,copy a _ | copy a _,port i => a.testBit i = true
  | _,_ => False

structure Match {d} (v w : Board d) (f : Vertex → Vertex) : Prop where
  maps : ∀ x, allowed v x → allowed w (f x)
  inj : ∀ x y, allowed v x → allowed v y → f x = f y → x = y
  edges : ∀ x y, allowed v x → allowed v y → (link x y ↔ link (f x) (f y))

def embeds {d} (v w : Board d) := ∃ f, Match v w f
def size (n) := record (@embeds (n+2)) (fun i => Box (2*(n+2)+i))

end Incidence

def fiftyNinthEntry := Incidence.size fiftyEighthEntry

namespace Incidence
open Vectors Vertex

variable {n d : Nat} {v w : Board d} {f : Vertex → Vertex}

theorem force {d} : Inevitable (@embeds d) := by
  intro x
  obtain ⟨i,j,l,h⟩ := dickson (2^d) x
  refine ⟨i,j,l,id,⟨?_,fun _ _ _ _ p => p,fun _ _ _ _ => Iff.rfl⟩⟩
  rintro (_|⟨a,k⟩) p
  · exact p
  obtain ⟨e,b⟩ := p
  exact ⟨_,Nat.lt_of_lt_of_le b (h _)⟩

theorem best (n) : Peak (fun k => ∃ s, Avoid (@embeds (n+2))
    (fun i => Box (2*(n+2)+i)) k s) (size n) :=
  recordExact force (fun _ => boxes _ _)

theorem capacity {A : Type} {s m} {x y : Nat → A}
    (h : ∀ i, i < s → ∃ j, j < m ∧ x i = y j)
    (p : ∀ i j, i < s → j < s → x i = x j → i = j) : s ≤ m := by
  have z : ((List.range s).map x).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    exact fun r t l e => Nat.ne_of_lt l
      (p _ _ (List.mem_range.mp r) (List.mem_range.mp t) e)
  have e : (List.range s).map x ⊆ (List.range m).map y := by
    intro a r
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp r
    obtain ⟨j,q,b⟩ := h i (List.mem_range.mp t)
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr q,b.symm⟩
  simpa using z.length_le_of_subset e

def heavy (v : Board d) := ∀ i, ∀ p : i < d,
  d < v ⟨2^i,Nat.pow_lt_pow_right (by decide) p⟩

theorem ports (a : Match v w f) (g : heavy v) (i) (p : i < d) :
    ∃ j, j < d ∧ f (port i) = port j := by
  have u := a.maps (port i) p
  cases e : f (port i) with
  | port j => exact ⟨j,by rw [e] at u;exact u,rfl⟩
  | copy b t =>
    let l := fun k => copy (2^i) k
    have m (k) (h : k < d+1) : allowed v (l k) :=
      ⟨_,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ h) (g i p)⟩
    have r (k) (h : k < d+1) : ∃ j, j < d ∧ f (l k) = port j := by
      have n := (a.edges (port i) _ p (m k h)).mp (by simp [l,link])
      rw [e] at n
      have y := a.maps _ (m k h)
      cases q : f (l k) with
      | port j => exact ⟨j,by rw [q] at y;exact y,rfl⟩
      | copy => rw [q] at n;contradiction
    have t := capacity (x:=fun k => f (l k)) r (fun k s u w h => by
      have e' := a.inj _ _ (m _ u) (m _ w) h
      exact (Vertex.copy.inj e').2)
    omega

end Incidence

end
end TreeColors
