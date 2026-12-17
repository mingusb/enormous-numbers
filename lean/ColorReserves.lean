import ColorFocus

namespace TreeColors
open Classical
noncomputable section
namespace Powers
open Blocks Maximal

theorem stretch {j k} (h : j ≤ k) (p : Pair) : points j p ⊆ points k p := by
  intro x e
  rcases List.mem_cons.mp e with rfl|l
  · exact List.mem_cons_self
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp l
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨i,List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp b) h),rfl⟩)

theorem recurrence {X : Type} (C : Nat → X) (L : List X) (h : ∀ j, C j ∈ L)
    (r k : Nat) : ∃ p : Pair, k ≤ p.1 ∧ 2 ≤ p.2 ∧ ∀ y ∈ points r p, C y = C p.1 := by
  obtain ⟨W,b,g⟩ := PET.powers r X L
  obtain ⟨m,u⟩ := Machine.boundOn W (fun x t => x.natAbs=t)
    (fun _ _ _ a b => a.symm.trans b)
  let off : Int := (m : Int) + (k : Int)
  obtain ⟨x,e,t,q,_,z⟩ := g (fun y => C (off+y).toNat) (fun _ => h _)
  have l := u x e _ rfl
  have pos : (k : Int) ≤ off + x := by unfold off;omega
  refine ⟨((off+x).toNat,t),by dsimp;omega,q,?_⟩
  intro y v
  rcases List.mem_cons.mp v with rfl|a
  · rfl
  obtain ⟨i,w,rfl⟩ := List.mem_map.mp a
  by_cases j : PET.power i = PET.nilp
  · have s := congrFun j t
    simp [PET.power,PET.nilp,← Int.natCast_pow] at s
    simp [s]
  have f := z _ (List.mem_map.mpr ⟨_,w,rfl⟩) j
  have a : off+(x+PET.power i t) = off+x+((t^(i+1) : Nat) : Int) := by
    rw [PET.power,Int.natCast_pow];omega
  dsimp only at f
  rw [a] at f
  dsimp
  rwa [show (off+x+((t^(i+1) : Nat) : Int)).toNat=(off+x).toNat+t^(i+1) by omega] at f

def Thick (p : SetN) := ∀ r, ∃ z : Pair, r ≤ z.1 ∧ 2 ≤ z.2 ∧ ∀ y ∈ points r z, p y
def needs : Collection := fun p => ¬Thick (opp p)

theorem avoid {l : List SetN} (e : From needs l) :
    ∃ k, ∀ i ≥ k, ∀ z : Pair, i ≤ z.1 → 2 ≤ z.2 →
      ∀ p ∈ l, ¬ (∀ x ∈ points i z, ¬p x) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨j,v⟩ := ih (fun _ h => e _ (List.mem_cons_of_mem _ h))
    obtain ⟨k,h⟩ := Classical.not_forall.mp (show ¬Thick (opp p) from e _ List.mem_cons_self)
    refine ⟨j+k,?_⟩
    intro i a z t s q b w
    rcases List.mem_cons.mp b with rfl|m
    · exact h ⟨z,by omega,s,fun x u => w _ (stretch (by omega : k ≤ i) z u)⟩
    exact v i (by omega) z t s q m w

theorem rich : ∃ U, Ultra U ∧ ∀ p, U p → Thick p := by
  have j : Joint needs := by
    intro l e n
    obtain ⟨k,v⟩ := avoid e
    let C := fun x => l.map (fun p => decide (p x))
    have f (x) : C x ∈ words [true,false] l.length :=
      wordsMem (by simp [C]) (fun i _ => by cases i <;> simp)
    obtain ⟨z,a,b,w⟩ := recurrence C _ f (n+k) (n+k)
    refine ⟨z.1,by omega,?_⟩
    intro p t
    apply Classical.byContradiction
    intro u
    apply v _ (by omega : k ≤ n+k) z a b p t
    intro x d g
    have q := List.map_inj_left.mp (w _ d) _ t
    rw [decide_eq_true g,decide_eq_false u] at q
    contradiction
  obtain ⟨U,u,g⟩ := extend j
  refine ⟨U,u,fun p v => ?_⟩
  apply Classical.byContradiction
  intro q
  apply u.clean v (g (a:=opp p) ?_)
  intro h
  apply q
  intro k
  obtain ⟨z,a,b,w⟩ := h k
  exact ⟨z,a,b,fun _ e => Classical.byContradiction (w _ e)⟩

end Powers

end
end TreeColors
