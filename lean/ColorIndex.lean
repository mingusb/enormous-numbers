import ColorWire

/-! A counting proof for the one-way index problem, with explicit
constants. It also applies to masks containing more than one position. -/
namespace TreeColors
open Classical
noncomputable section
namespace Wire
open Query Suite Lot

def decode (E : Writer) (D : Reader) (x : Tape) (s i : Nat) : Bool :=
  D s (E s x) (One i)

theorem perMessage (s b m) (E : Writer) (D : Reader) (v : ∀ x, E s x < 2^b) :
    sum (inputs m) (fun x => 2^matchesAt m x (decode E D x s)) ≤ 2^b*3^m := by
  let p := fun x j => 2^matchesAt m x (fun i => D s j (One i))
  have t := sumMono (fun x => term (List.mem_range.mpr (v x)) (p x)) (inputs m)
  apply Nat.le_trans t
  rw [swap]
  have e : (fun j => sum (inputs m) (fun x => p x j)) = (fun _ : Nat => 3^m) :=
    funext (fun _ => allVotes _ _)
  rw [e,const,List.length_range]
  exact Nat.le_refl _

theorem perInput {K k x E D}
    (p : ∀ i, i < 8*k → 7*K ≤ 8*tally (List.range K) (fun s => decode E D x s i = x i)) :
    K*2^(7*k) ≤ sum (List.range K) (fun s => 2^matchesAt (8*k) x (decode E D x s)) := by
  have r := expected (List.range K) (8*k) x (decode E D x) (by rw [List.length_range]; exact p)
  rw [List.length_range] at r
  have q : 7*K*(8*k) = 8*(K*(7*k)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (7*K) 8, Nat.mul_comm 7 K]
    simp only [Nat.mul_assoc]
  rw [q] at r
  have u := Nat.le_of_mul_le_mul_left r (by decide : 0 < 8)
  have t := convex (List.range K) (fun s => matchesAt (8*k) x (decode E D x s))
    (b:=7*k) (by rw [List.length_range]; exact u)
  rwa [List.length_range] at t

theorem index {K b k} {E : Writer} {D : Reader} (h : 0 < K) (v : ∀ s x, E s x < 2^b)
    (p : ∀ x i, i < 8*k → 7*K ≤ 8*tally (List.range K) (fun s => decode E D x s i = x i)) :
    2*k ≤ b := by
  let m := 8*k
  have a := sumMono (fun x => perInput (p x)) (inputs m)
  rw [const,Suite.length,swap] at a
  have r := sumMono (fun s => perMessage s b m E D (v s)) (List.range K)
  rw [const,List.length_range] at r
  have t := Nat.le_trans a r
  rw [Nat.mul_left_comm (2^m) K] at t
  have cap := Nat.le_of_mul_le_mul_left t h
  have g : 2^(2*k) * 3^m ≤ 2^m * 2^(7*k) := by
    unfold m
    rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide : 2^2*3^8 ≤ 2^8*2^7) k
  have eq := Nat.le_of_mul_le_mul_right (Nat.le_trans g cap) (Nat.pow_pos (by decide : 0 < 3))
  exact Nat.le_of_not_lt (fun u => Nat.not_lt_of_le eq (Nat.pow_lt_pow_right (by decide) u))

theorem point {i j w} (x : Tape) (h : i ≤ j) (l : j < i+w) :
    Scan.seen (masked x (One j)) i w = x j := by
  cases e : x j with
  | false =>
    have a : masked x (One j) = Blank := by
      funext u
      by_cases t : j = u
      · subst u; simp [masked,e,Blank]
      simp [masked,Query.One,t,Blank]
    rw [a,Scan.onBlank]
  | true =>
    have a : masked x (One j) = One j := by
      funext u
      by_cases t : j = u
      · subst u; simp [masked,e]
      simp [masked,Query.One,t]
    rw [a,Scan.onOne _ _ _ h l]

theorem cost {w b k} (s : Works (fun x => Scan.seen x 0 w) b)
    (a : 8*k ≤ w) : 2*k ≤ b := by
  obtain ⟨K,h,E,D,v,t⟩ := s
  apply index (D:=D) h v
  intro x i l
  have e := t x (One i)
  dsimp only at e
  rw [point x (Nat.zero_le i) (by omega : i < 0+w)] at e
  exact e

open PlotScale

theorem compare {a b : Nat} (ha : 4 ≤ a) (e : 8*a ≤ b) (r x : Nat) (p : 1 ≤ x) :
    8 * arrows a r x ≤ arrows b r x := by
  induction r generalizing x with
  | zero =>
    change 8 * (a*x) ≤ b*x
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ e
  | succ r ih =>
    cases x with
    | zero => omega
    | succ x =>
      have l : 1 ≤ arrows a (r+1) x := by
        cases x with
        | zero => exact Nat.le_refl _
        | succ x =>
          exact Nat.le_trans (Nat.succ_pos x) (Nat.le_of_lt ((vertical (by omega : 2 ≤ a) (r+1)).2 _ (Nat.succ_pos _)))
      exact Nat.le_trans (ih _ l)
        (Ramsey.weak (vertical (by omega : 2 ≤ b) r).1
          (bases (by omega : 2 ≤ a) (by omega : a ≤ b) (r+1) _ _ (Nat.le_refl x)))

theorem separated {a b : Nat} (h : 4 ≤ a) (e : 8*a ≤ b) (t : Nat) :
    8 * repeatOp unit t a ≤ repeatOp unit t b := by
  induction t with
  | zero => exact e
  | succ i ih =>
    have x := iterBound h i
    have u : repeatOp unit i a ≤ repeatOp unit i b := by omega
    have r := compare x ih (repeatOp unit i a - 2) _ (by omega : 1 ≤ repeatOp unit i a)
    have v := iterBound (show 4 ≤ b by omega) i
    exact Nat.le_trans r (Nat.le_trans (Ramsey.weak (vertical (by omega : 2 ≤ repeatOp unit i b)
      (repeatOp unit i a - 2)).1 u) (levels (by omega : 2 ≤ repeatOp unit i b)
      (Nat.sub_le_sub_right u 2) _))

theorem lower {n} (h : 64 ≤ n) :
    repeatOp unit (Machine.best n) n < bits n := by
  have p : 2 ≤ n := by omega
  obtain ⟨a,b,w,e⟩ := (Machine.bestSpec p).1
  have r : n*n ≤ Machine.best n := (Machine.bestSpec p).2 _
    ⟨.zero,.mul .x .x,show 1+3 ≤ n by omega,.product .vx .vx⟩
  have v : 8*n ≤ Machine.best n := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 8 ≤ n)) r
  have m : 4 ≤ Machine.best n := by omega
  have u := (best n).1 _ ⟨Scan.device a b,⟨w,Nat.le_trans Scan.overhead h⟩,Scan.window m e⟩
  have t := separated (by omega : 4 ≤ n) v (Machine.best n)
  have z := cost (k:=repeatOp unit (Machine.best n) n) u (Nat.le_trans t (Nat.le_add_right _ 2))
  have l := iterBound (by omega : 4 ≤ n) (Machine.best n)
  omega

end Wire

theorem twentiethLarge : 256 ≤ twentiethEntry :=
  Nat.le_trans nineteenthLarge (Nat.le_of_lt twentiethWins)

namespace PlotScale

theorem twentyFirstJump : repeatOp unit (Machine.best twentiethEntry) twentiethEntry < twentyFirstEntry :=
  Wire.lower (Nat.le_trans (by decide : 64 ≤ 256) twentiethLarge)

end PlotScale

theorem twentyFirstWins : twentiethEntry < twentyFirstEntry := by
  have h := twentiethLarge
  have t : twentiethEntry < Machine.best twentiethEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < twentiethEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega : 4 ≤ twentiethEntry)
    (by omega : 0 < Machine.best twentiethEntry)) PlotScale.twentyFirstJump

end
end TreeColors
