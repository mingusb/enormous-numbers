import RooksRules

namespace Rooks
open Classical
noncomputable section

universe u v
structure Sound (s : Size.{u}) : Prop where
  mark : ∀ {A B}, s.name A = s.name B → A = B
  see : ∀ {v w}, s.showAt v = s.showAt w → v = w
  ok : ∀ {p}, p ∈ tests s → p ∈ checks

variable {s : Size.{u}} {t : Size.{max u v}}

theorem Sound.one (h : Sound s) {A : Type u} {v w : A} (e : s.dot v = s.dot w) :
    v = w := eq_of_heq (Sigma.mk.inj (h.see e)).2

theorem inSmall : Sound small := by
  refine ⟨fun e => eq_of_heq (Sigma.mk.inj (Card.mid.inj e)).2,
    fun e => Card.low.inj e,fun m => ?_⟩
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem inMiddle : Sound middle := by
  refine ⟨fun e => eq_of_heq (Sigma.mk.inj (Card.high.inj e)).2,
    fun e => Card.mid.inj e,fun m => ?_⟩
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem inLarge : Sound large := by
  refine ⟨fun e => eq_of_heq (Sigma.mk.inj (Card.top.inj e)).2,
    fun e => Card.high.inj e,fun m => ?_⟩
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem inUpper : Sound upper := by
  refine ⟨fun e => Card.sky.inj e,fun e => Card.top.inj e,fun m => ?_⟩
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem fromPieces {p} (m : p ∈ pieces) : p ∈ checks := by
  simp only [checks,List.mem_append,m,true_or]

def liftOK (s : Size.{u}) (t : Size.{max u v}) :=
  ∀ ⦃p⦄, p ∈ lifts.{u,v} s t → p ∈ checks

theorem up01 : liftOK.{0,1} small middle := by
  intro c m
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem up02 : liftOK.{0,2} small large := by
  intro c m
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem up03 : liftOK.{0,3} small upper := by
  intro c m
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem up12 : liftOK.{1,2} middle large := by
  intro c m
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem up13 : liftOK.{1,3} middle upper := by
  intro c m
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem up23 : liftOK.{2,3} large upper := by
  intro c m
  simp only [checks,List.mem_append,m,or_true]

theorem more0 {q} (m : q ∈ next small middle) : q ∈ checks := by
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem more1 {q} (m : q ∈ next middle large) : q ∈ checks := by
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem more2 {q} (m : q ∈ next large upper) : q ∈ checks := by
  simp only [checks,List.mem_append,m,true_or,or_true]

end
end Rooks
