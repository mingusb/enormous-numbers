import RooksCommon

namespace Rooks
open Classical
noncomputable section


open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {n : Nat} {a b c d : Jack}

theorem commonOK {S : List Jack} (h : ∀ i ∈ S, price i ≤ n)
    {f} (m : f ∈ Harmonics.common S) : works f (n+128) := by
  obtain ⟨a,u,v⟩ := List.mem_flatMap.mp m
  have z := h a u
  rcases List.mem_append.mp v with t|t
  · simp at t
    rcases t with rfl | rfl | rfl | rfl | rfl
    · exact dirOK (by omega)
    · exact eraseOK z
    · exact equalOK z
    · exact clearOK z
    · exact leadOK z
  rcases List.mem_append.mp t with p|p
  · cases a <;> simp [Harmonics.fitting] at p
    · change max _ _ + 12 ≤ n at z
      rcases p with rfl|rfl
      · exact firstOK (by omega) (by omega)
      · exact secondOK (by omega) (by omega)
    · change max _ _ + 12 ≤ n at z
      subst f
      exact plugOK (by omega) (by omega)
  obtain ⟨b,w,l⟩ := List.mem_flatMap.mp p
  have q := h b w
  simp at l
  rcases l with rfl|rfl|rfl|rfl
  · exact firstOK z q
  · exact secondOK z q
  · exact plugOK z q
  exact dirOK (by change max _ _ + 12 ≤ _; omega)

theorem serialOK {f : Link a b} {g : Link b c}
    (h : works ⟨a,b,f⟩ n) (l : works ⟨b,c,g⟩ n) :
    works ⟨a,c,fun Y x => g Y (f Y x)⟩ (n+128) := by
  refine ⟨Nat.le_trans h.src (Nat.le_add_right _ _),Nat.le_trans l.dst (Nat.le_add_right _ _),?_⟩
  intro I e Y x t v
  exact calcAt.later (l.go.atValue _ t (h.go e Y x t v)) (by omega)

theorem forkOK {f : Link a b} {g : Link a c}
    (h : works ⟨a,b,f⟩ n) (l : works ⟨a,c,g⟩ n) :
    works ⟨a,tensor b c,fun Y x => (f Y x,g Y x)⟩ (n+128) := by
  refine ⟨Nat.le_trans h.src (Nat.le_add_right _ _),?_,?_⟩
  · have u : price b ≤ n := h.dst
    have v : price c ≤ n := l.dst
    change max _ _ + 12 ≤ _
    omega
  intro I e Y x t v
  exact calcAt.later (item.pair inUpper (h.go e Y x t v) (l.go e Y x t v)) (by omega)

theorem socketOK {f : Link (tensor a b) c} (h : works ⟨tensor a b,c,f⟩ n) :
    works ⟨a,.map b c,fun Y x y => f Y (x,y)⟩ (n+128) := by
  have u : max (price a) (price b) + 12 ≤ n := h.src
  have v : price c ≤ n := h.dst
  refine ⟨show price a ≤ _ from by omega,show max (price b) (price c) + 12 ≤ _ from by omega,?_⟩
  intro I e Y x t l
  let B := fun i => port (Y i) b
  have p := item.pair inUpper (item.pull l (e.overOld B)) (e.point B)
  have d := calcAt.pull t (e.overOld B)
  have q := h.go.atValue (Y:=fun i : Sigma B => Y i.1) (fun i => (x i.1,i.2)) d p
  exact calcAt.later (item.lambda (g:=fun i y => f (Y i) (x i,y))
    (chart t b) (chart t c) q) (by omega)

theorem feedbackOK {f : Link (tensor a b) flag} (h : works ⟨tensor a b,flag,f⟩ n)
    (s : Harmonics.stable f) : works ⟨a,b,fun Y x => Classical.choose (s Y x)⟩ (n+128) := by
  have u : max (price a) (price b) + 12 ≤ n := h.src
  refine ⟨show price a ≤ _ from by omega,show price b ≤ _ from by omega,?_⟩
  intro I e Y x t l
  let B := fun i => port (Y i) b
  have p := item.pair inUpper (item.pull l (e.overOld B)) (e.point B)
  have d := calcAt.pull t (e.overOld B)
  have q := h.go.atValue (Y:=fun i : Sigma B => Y i.1) (fun i => (x i.1,i.2)) d p
  apply calcAt.later
  · apply item.byGraph (chart t b)
    apply (truth q).change
    intro i
    have g := choose_spec (s (Y i.1) (x i.1))
    exact ⟨fun z => (g.2 i.2 z).symm,fun z => by
      change (f (Y i.1) (x i.1,i.2)).down
      rw [z]
      exact g.1⟩
  omega

end
end Rooks
