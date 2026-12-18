import CanopyCofinal

/-! A route is usable at budget n if each of its labels is at
most n. We may follow the same label arbitrarily many times.
The first success of a network supplies a route of that length. -/

namespace Canopy.Witness
noncomputable section

inductive route (n : Nat) : Tree → Nat → Prop
  | stay (t) : route n t 0
  | follow {f : Nat → Tree} {i k} : i ≤ n → route n (f i) k → route n (.fork f) (k+1)

variable {b u : Scale} {n k m x p i : Nat} {q : Net} {t : Tree}

theorem shorter (h : route n t m) (a : k ≤ m) : route n t k := by
  induction h generalizing k with
  | stay t => obtain rfl := Nat.eq_zero_of_le_zero a; exact .stay t
  | @follow f i m d _ ih =>
    cases k with
    | zero => exact .stay _
    | succ j => exact .follow d (ih (Nat.le_of_succ_le_succ a))

theorem under {f : Nat → Tree} (l : i ≤ n) (a : route n (f i) k) :
    route n (.fork f) k := shorter (.follow l a) (Nat.le_succ _)

theorem pathTo (a : firstHit u q p m) (e : x+k = m) :
    route n (descend (edges u (advance q) p) x) k := by
  induction k generalizing x with
  | zero => exact .stay _
  | succ k ih =>
    have s := (steps (b:=spark) lit a (k+1) x e n).1
    have w : edges u (advance q) p (chosen x 0) x := circuit.mpr ⟨rfl,a.2 _ (by omega)⟩
    rw [restored s]
    apply route.follow (Nat.zero_le n)
    rw [ite_eq_left w]
    exact ih (x:=x+1) (by omega)

theorem pilot (a : firstHit (run b t) q n m) (l : port (advance q)+1 ≤ n) :
    route n (reflect b t) (m+3) := by
  apply route.follow l
  rw [ahead,forest,plugged]
  apply route.follow (Nat.le_refl n)
  exact .follow (Nat.zero_le n) (pathTo a (Nat.zero_add _))

theorem guided (l : port (advance giant)+1 ≤ n) (h : realizes b n 0 t x) :
    route n (crown (reflect b) t) (K x) := by
  have e := pilot (correct (t:=t) (b:=b) (knuth _) n) l
  have v := K_mono h.1 (Nat.le_of_lt h.2)
  exact under (f:=level (reflect b) t) (Nat.zero_le n)
    (shorter e (Nat.le_trans v (Nat.le_add_right _ 3)))

theorem surface (s : Tree) (u : Jump) (x) (a : route n (u x) k) :
    route n (explore s u x) k := by
  cases s with
  | tip => exact under (f:=level u x) (Nat.zero_le n) a
  | fork f =>
    let v : Jump := fun x => .fork (ahead (crown u x)
       (fun i => explore (f i) (crown u) x))
    apply under (f:=level v x) (Nat.zero_le n)
    change route n (v x) k
    exact under (f:=ahead (crown u x) (fun i => explore (f i) (crown u) x))
      (Nat.zero_le n) (under (f:=level u x) (Nat.zero_le n) a)

theorem pathOut (l : port (advance giant)+1 ≤ n) (h : realizes b n 0 t x) :
    route n (excursion b t) (K x) := by
  let a := crown (reflect b) t
  exact surface a (reflect b) a (under (f:=ahead a (forest (run b a)))
    (Nat.zero_le n) (guided l h))

end
end Canopy.Witness
