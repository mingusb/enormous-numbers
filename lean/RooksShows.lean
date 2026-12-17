import RooksGame

/-! A game may be reused on tables with different cards.
The depth counts actual changes of turn, including a choice of two
identical continuations, which reverses who must succeed. -/
namespace Rooks
open Classical
noncomputable section


structure Desk (I : Type 4) where
  width : Nat
  atRow : I → Table

variable {I : Type 4} {e : Desk I} {p q : I → Prop} {m n : Nat}

def names (e : Desk I) (x : I → Card) :=
  ∃ j, j < e.width ∧ ∀ i, e.atRow i j = x i

def shows (e : Desk I) (p : I → Prop) (n : Nat) :=
  ∃ g ∈ stock e.width n, ∀ i, win g (e.atRow i) ↔ p i

theorem shows.later (a : shows e p n) {r} (h : n ≤ r) : shows e p r := by
  induction h with
  | refl => exact a
  | step _ ih =>
    obtain ⟨g,b,d⟩ := ih
    exact ⟨g,by rw [stock]; exact List.mem_append_left _ (List.mem_append_left _ b),d⟩

theorem shows.change (a : shows e p n) (h : ∀ i, p i ↔ q i) : shows e q n := by
  obtain ⟨g,b,d⟩ := a
  exact ⟨g,b,fun i => (d i).trans (h i)⟩

theorem examine {c : Check} {x y z : I → Card} (t : c ∈ checks)
    (u : names e x) (v : names e y) (w : names e z) :
    shows e (fun i => c (x i) (y i) (z i)) 0 := by
  obtain ⟨a,h,r⟩ := u
  obtain ⟨b,j,s⟩ := v
  obtain ⟨d,k,l⟩ := w
  refine ⟨.inspect c a b d,?_,fun i => by rw [win,r,s,l]⟩
  rw [stock,openings]
  exact List.mem_flatMap.mpr ⟨c,t,List.mem_flatMap.mpr ⟨a,List.mem_range.mpr h,
    List.mem_flatMap.mpr ⟨b,List.mem_range.mpr j,List.mem_map.mpr ⟨d,List.mem_range.mpr k,rfl⟩⟩⟩⟩

theorem shows.offer (a : shows e p n) (b : shows e q n) :
    shows e (fun i => ¬ p i ∨ ¬ q i) (n+1) := by
  obtain ⟨g,u,r⟩ := a
  obtain ⟨f,v,s⟩ := b
  refine ⟨.choose g f,?_,fun i => by rw [win,r,s]⟩
  rw [stock]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨g,u,List.mem_map.mpr ⟨f,v,rfl⟩⟩))

theorem shows.flip (a : shows e p n) : shows e (fun i => ¬ p i) (n+1) :=
  (a.offer a).change fun _ => by simp

theorem shows.both (a : shows e p n) (b : shows e q m) :
    shows e (fun i => p i ∧ q i) (max n m+2) :=
  ((a.later (Nat.le_max_left n m) |>.offer (b.later (Nat.le_max_right n m))).flip).change
    fun _ => by simp

theorem shows.either (a : shows e p n) (b : shows e q m) :
    shows e (fun i => p i ∨ q i) (max n m+2) :=
  ((a.later (Nat.le_max_left n m)).flip.offer (b.later (Nat.le_max_right n m)).flip).change
    fun _ => by simp

theorem shows.iff (a : shows e p n) (b : shows e q m) :
    shows e (fun i => p i ↔ q i) (max n m+5) :=
  (((a.both b).either (a.flip.both b.flip)).later (by omega)).change fun i => by
    by_cases h : p i <;> simp [h]

end
end Rooks
