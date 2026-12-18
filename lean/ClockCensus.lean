import ClockTranslation

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

universe u v
theorem fixedLength {α : Type u} {β : Type v} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h, ih, Nat.succ_mul, Nat.add_comm]

theorem arrowLength (xs : List (Type u)) (ys : List (Type v)) :
    (arrowsAt xs ys).length = xs.length * ys.length :=
  fixedLength _ _ _ (fun _ => List.length_map _)

def types (p : Pool) := p.low.length + p.high.length

theorem enrichLength (p : Pool) : types (enrich p) + 1 = (types p + 1)^2 := by
  unfold types enrich
  simp only [List.length_append, List.length_map, arrowLength, Nat.pow_two,
    Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  omega

theorem typesCount (d : Nat) : types (pools d) + 1 = 10^(2^d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pools, enrichLength, ih, Nat.pow_succ 2, Nat.pow_mul]

theorem oneLength [Track.{u}] (xs : List (Type u)) :
    (oneBank xs).length = xs.length * 16 :=
  fixedLength _ _ _ (fun _ => rfl)

theorem twoLength [Track.{u}] [Track.{v}] [Track.{max u v}]
    (xs : List (Type u)) (ys : List (Type v)) :
    (twoBanks.{u,v} xs ys).length = xs.length * (ys.length * 5) :=
  fixedLength _ _ _ (fun _ => fixedLength _ _ _ (fun _ => rfl))

set_option maxRecDepth 2048 in
theorem population (p : Pool) :
    (operations p).length = 339 + 16*types p + 5*(types p)^2 := by
  have a : arithmetic.length = 23 := rfl
  have b : ports.length = 24 := rfl
  have c : containers.length = 22 := rfl
  have d : devices.length = 267 := rfl
  simp only [operations, dictionary, List.length_append, List.length_cons, List.length_nil,
    oneLength, twoLength, a, b, c, d, types, Nat.pow_two, Nat.mul_add, Nat.add_mul,
    ← Nat.mul_assoc _ _ 5]
  omega

end
end ReturnLaw.Transfer
