import ExchangeAlignment

namespace Exchanges
open Classical
noncomputable section

open Parity (Port Point parallel)
attribute [local irreducible] rounds lenses checks Parity.depth

def routes (e : Layout) (axes : List Port) (v : Bool) : List Direction :=
  ((List.finRange 17).filter (fun i => decide (i ∈ axes))).map (some ∘ e) ++
    if v then [none] else []

theorem lengthRoutes (e a v) : (routes e a v).length ≤ 18 := by
  unfold routes
  rw [List.length_append,List.length_map]
  have h := List.length_filter_le (fun i => decide (i ∈ a)) (List.finRange 17)
  rw [List.length_finRange] at h
  cases v <;> simp <;> omega

def locate (e : Layout) (x : Office) (p : Point) : Office :=
  ⟨fun i => if h : ∃ j, e j = i then post (p.1 (choose h)) else x.slot i,store p.2⟩

@[simp] theorem stored (x : Tray) : store (packet x) = x := by
  funext i
  simp only [store,packet,receive]
  rfl

theorem located {e : Layout} (a : faithful e) (x p) :
    showAt e (locate e x p) = p := by
  apply Prod.ext
  · funext i
    have j : ∃ k, e k = e i := ⟨i,rfl⟩
    simp only [showAt,locate,dite_eq_left j,mutualKey,a _ _ (choose_spec j)]
  exact packed _

theorem permitted {e x p axes v} (a : parallel axes v (showAt e x) p) :
    away (routes e axes v) x (locate e x p) := by
  constructor
  · intro i b
    simp only [locate]
    split
    · rename_i h
      have k : choose h ∉ axes := by
        intro w
        exact b (List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr
          ⟨List.mem_finRange _,decide_eq_true w⟩,congrArg some (choose_spec h)⟩))
      rw [← a.1 _ k]
      simp only [showAt,choose_spec h,receive]
    rfl
  intro b
  have w : v = false := by cases v <;> simp_all [routes]
  rw [locate,← a.2 w]
  exact (stored _).symm

theorem back {e x y axes v} (u : faithful e) (a : away (routes e axes v) x y) :
    parallel axes v (showAt e x) (showAt e y) := by
  constructor
  · intro i b
    apply congrArg send
    apply a.1
    intro z
    rcases List.mem_append.mp z with c|c
    · obtain ⟨j,t,q⟩ := List.mem_map.mp c
      have g : j = i := u _ _ (Option.some.inj q)
      exact b (g ▸ of_decide_eq_true (List.mem_filter.mp t).2)
    cases v <;> simp at c
  intro z
  exact congrArg packet (a.2 (by simp [routes,z]))

end
end Exchanges
