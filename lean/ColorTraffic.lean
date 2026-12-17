import ColorPorts

namespace TreeColors
open Classical
noncomputable section
namespace Ports
open Desk

def once {A : Type} : List A → List A
  | [] => []
  | x::xs => if x ∈ xs then once xs else x::once xs

theorem onceSpec {A : Type} (l : List A) :
    (once l).Nodup ∧ ∀ x, x ∈ once l ↔ x ∈ l := by
  induction l with
  | nil => simp [once]
  | cons a l ih =>
    rw [once]
    split
    · rename_i e
      refine ⟨ih.1,?_⟩
      intro x
      rw [ih.2,List.mem_cons]
      exact ⟨fun t => .inr t,fun t => t.elim (fun eq => eq.symm ▸ e) id⟩
    rename_i e
    refine ⟨List.nodup_cons.mpr ⟨fun t => e ((ih.2 _).mp t),ih.1⟩,?_⟩
    intro x
    rw [List.mem_cons,List.mem_cons,ih.2]

abbrev Packet := Cmd × Cmd × Nat
def leftPort (e : Packet) := e.1
def rightPort (e : Packet) := e.2.1

def load (f n p q) := minimum (Solves f (Cmd.seq p q) n)
def traffic (f : Rate) (n : Nat) : List Packet :=
  once ((pool n).flatMap fun p =>
    (pool n).flatMap fun q =>
      (List.range (load f n p q)).map (fun j => (p,q,j)))
def cost (s : List Packet) :=
  minimum (fun k => ∃ c, valid leftPort rightPort s k c)
def switchTime (f n) := cost (traffic f n)

theorem legal {f n p q i} (u : depth p ≤ n) (v : depth q ≤ n) (l : i < load f n p q) :
    (p,q,i) ∈ traffic f n := by
  apply ((onceSpec _).2 _).mpr
  exact List.mem_flatMap.mpr ⟨_,covers u,List.mem_flatMap.mpr
    ⟨_,covers v,List.mem_map.mpr ⟨i,List.mem_range.mpr l,rfl⟩⟩⟩

theorem exactCost {s : List Packet} (h : s.Nodup) :
    (∃ c, valid leftPort rightPort s (cost s) c) ∧
      ∀ k, cost s ≤ k ↔ bound leftPort s k ∧ bound rightPort s k := by
  have b (L : Packet → Cmd) : bound L s s.length := fun _ => List.length_filter_le _ _
  obtain ⟨⟨c,w⟩,l⟩ := minimumSpec (P:=fun k => ∃ c, valid leftPort rightPort s k c)
    ⟨_,konig h (b _) (b _)⟩
  have u : valid rightPort leftPort s (cost s) c :=
    ⟨w.1,fun e i d j v t => w.2 e i d j v t.symm⟩
  refine ⟨⟨_,w⟩,fun k => ⟨fun q => ⟨fun x => Nat.le_trans (necessary h w x) q,
    fun x => Nat.le_trans (necessary h u x) q⟩,fun t => l _ (konig h t.1 t.2)⟩⟩

theorem block {p q f n} (u : depth p ≤ n) (v : depth q ≤ n) :
    load f n p q ≤ switchTime f n := by
  let s := traffic f n
  have b : s.Nodup := (onceSpec _).1
  have l := ((exactCost b).2 (cost s)).mp (Nat.le_refl _)
  let tag := fun i : Nat => (p,q,i)
  have a : ((List.range (load f n p q)).map tag).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro i j h e
    exact (Nat.ne_of_lt h) (Prod.mk.inj (Prod.mk.inj e).2).2
  have sub : (List.range (load f n p q)).map tag ⊆ atPort leftPort s p := by
    intro e t
    obtain ⟨i,w,rfl⟩ := List.mem_map.mp t
    exact inside.mpr ⟨legal u v (List.mem_range.mp w),rfl⟩
  have t := Nat.le_trans (a.length_le_of_subset sub) (l.1 p)
  rw [List.length_map,List.length_range] at t
  exact t

theorem strict : Summit.Lift switchTime := by
  intro f n h p v a w
  have s : Solves f (.seq p .inc) n (v+1) := .seq w .inc
  have l : load f n p .inc = v+1 :=
    (List.cons.inj (unique (minimumSpec (P:=Solves f (.seq p .inc) n) ⟨_,s⟩).1 s)).1
  exact Nat.le_trans (Nat.le_of_eq l.symm) (block a (by change 1 ≤ n;omega))

end Ports

end
end TreeColors
