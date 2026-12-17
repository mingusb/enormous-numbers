import HarmonicsLogic

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}

theorem Gate.ite {z : ∀ Y, I Y → F Y} [v : ∀ Y i, Decidable (p Y i)]
    (a : Gate (F:=Flag) e p k) (b : Gate (F:=F) e x n) (c : Gate (F:=F) e z m) :
    Gate (F:=F) e (fun Y i => if p Y i then x Y i else z Y i) (2 * max (max n m) k + 20) := by
  intro r h
  have d := (b h).dst
  let y := d.here e
  have s := ((a.under d).and ((b.under d).test y)).or
      ((a.under d).neg.and ((c.under d).test y))
  refine (d.solves (I:=I) (s (h.pair d)) ?_).grow ?_
  · intro Y i j
    dsimp only
    by_cases hp : p Y i <;> simp [hp]
  omega

theorem Gate.zero (e : Desk I) : Gate (F:=Clock) e (fun _ _ => 0) 2 :=
  Gate.source (v:=fun _ => 0) e (primitive (b:=start) (by simp [fixed]))

theorem Gate.succ {a : ∀ Y, I Y → Nat} (t : Gate (F:=Clock) e a n) :
    Gate (F:=Clock) e (fun Y i => (a Y i).succ) (n+1) := by
  have c : Fed (I:=Clock) (F:=Clock) (fun _ i => i.succ) 0 :=
    primitive (b:=tick) (by simp [fixed])
  exact (t.link c).grow (by omega)

theorem Gate.nat (j : Nat) (e : Desk I) :
    Gate (F:=Clock) e (fun _ _ => j) (2+j) := by
  induction j with
  | zero => exact Gate.zero e
  | succ _ h => exact h.succ

theorem Gate.nil (d : Form F n) (e : Desk I) :
    Gate (F:=buses F) e (fun _ _ => []) (n+3) :=
  Gate.source (v:=fun _ => []) e (available.equip d (b:=clear (jack F)) (by simp))

theorem Gate.cons {b : ∀ Y, I Y → List (F Y)} (s : Gate (F:=F) e x n)
    (t : Gate (F:=buses F) e b m) :
    Gate (F:=buses F) e (fun Y i => x Y i :: b Y i) (max n m + 2) := by
  intro r h
  have z := available.equip (j:=jack F) (s h).dst (b:=lead (jack F)) (by simp)
  have w := stockSeq ((s h).pair (t h)) z
  exact w.grow (by omega)

end
end Harmonics
