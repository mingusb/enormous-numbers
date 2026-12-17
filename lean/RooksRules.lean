import RooksCalc

namespace Rooks
open Classical
noncomputable section


variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

theorem query.showNow (r : query e p n) : shows e p n :=
  r (access.here e)

theorem calcAt.rel {c} (t : c ∈ checks) (r : calcAt e x n) (s : calcAt e y m) (u : calcAt e z k) :
    query e (fun i => c (x i) (y i) (z i)) (max n (max m k) + 12) := by
  intro J f a b
  apply shows.later
  · exact (r.pull b).value.bind ((s.pull b.keep).value.bind ((u.pull b.keep.keep).value.bind
      (examine t (Desk.focus _ _).keep.keep (Desk.focus _ _).keep (Desk.focus _ _))))
  omega

theorem calcAt.transform {c} (r : calcAt e x n) (t : c ∈ checks)
    (u : ∀ i w, c (x i) w w ↔ w = y i) : calcAt e y (n+12) := by
  intro J f a b w v
  exact ((calcAt.rel t (r.pull b) v.read v.read).showNow.change
    (fun j => u (a j) (w j))).later (by omega)

theorem calcAt.reverse {c} (r : calcAt e x n) (t : c ∈ checks)
    (u : ∀ i w, c w (x i) w ↔ w = y i) : calcAt e y (n+12) := by
  intro J f a b w v
  exact ((calcAt.rel t v.read (r.pull b) v.read).showNow.change
    (fun j => u (a j) (w j))).later (by omega)

theorem calcAt.combine {c} (r : calcAt e x n) (s : calcAt e y m) (t : c ∈ checks)
    (u : ∀ i w, c (x i) (y i) w ↔ w = z i) : calcAt e z (max n m+12) := by
  intro J f a b w v
  exact ((calcAt.rel t (r.pull b) (s.pull b) v.read).showNow.change
    (fun j => u (a j) (w j))).later (by omega)

theorem calcAt.extract {c} (r : calcAt e x n) (s : calcAt e y m) (t : c ∈ checks)
    (u : ∀ i w, c w (x i) (y i) ↔ w = z i) : calcAt e z (max n m+12) := by
  intro J f a b w v
  exact ((calcAt.rel t v.read (r.pull b) (s.pull b)).showNow.change
    (fun j => u (a j) (w j))).later (by omega)

end
end Rooks
