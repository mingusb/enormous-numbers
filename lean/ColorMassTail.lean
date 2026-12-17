import ColorPipeline

namespace TreeColors
open Classical
noncomputable section
namespace Pipeline
open Lot

def ten (k : Nat) (w : Tape) := ∀ i ∈ w.take k, i < 10

theorem prefixCount (k m : Nat) : mass digits (k+m) (ten k) = 10^k*16^m := by
  induction k with
  | zero =>
    have e : ten 0 = fun l => ∀ _ ∈ l, True := by funext l;simp [ten]
    rw [e,Nat.zero_add,product,total,Nat.pow_zero,Nat.one_mul]
    rfl
  | succ k ih =>
    have y : k+1+m = (k+m)+1 := by omega
    have a : tally digits (fun i => i < 10) = 10 := by
      change tally [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] _ = _
      simp [tally,sum]
    rw [y,mass,Nat.pow_succ,Nat.mul_comm (10^k),Nat.mul_assoc,← ih]
    calc
      _ = tally digits (fun i => i < 10) * mass digits (k+m) (ten k) := by
        rw [tally,← sumMul]
        apply congrArg (sum digits)
        funext x
        by_cases b : x < 10
        · have q : (fun l => ten (k+1) (x::l)) = ten k := by funext l;simp [ten,b]
          rw [q,ite_eq_left b,Nat.one_mul]
        have q : (fun l => ten (k+1) (x::l)) = fun _ => False := by
          funext l;simp [ten,b]
        rw [q,never,ite_eq_right b,Nat.zero_mul]
      _ = _ := by rw [a]

def cheap (k n b : Nat) := ∀ s, (packet s).length ≤ k → ∀ v, Result s n v → v < b

theorem caps (k n) : ∃ b, cheap k n b := by
  let l := words digits k
  obtain ⟨b,h⟩ := Machine.boundOn l (fun w v => Output n w v) (fun _ _ _ => unambiguous)
  refine ⟨b+1,?_⟩
  intro s a v t
  apply Nat.lt_succ_of_le
  apply h (packet s) _ _ ⟨s,[],List.append_nil _,t⟩
  apply wordsMem a
  intro i q
  apply List.mem_range.mpr
  rcases List.mem_append.mp q with m|m
  · exact Nat.lt_trans (tokens s i m) (by decide)
  rw [List.mem_singleton.mp m];decide

theorem longPacket {n b k w} (e : cheap k n b) (u : Tail n b w) :
    k ≤ List.length w ∧ ten k w := by
  obtain ⟨r,y,s,t,rfl,a⟩ := u
  have j : k < (packet s).length := Nat.lt_of_not_ge
    (fun f => Nat.not_lt_of_ge y (e s f r a))
  have p : k ≤ (body s).length := by simp [packet] at j;omega
  refine ⟨by rw [List.length_append];omega,?_⟩
  unfold ten packet
  rw [List.append_assoc,List.take_append_of_le_length p]
  exact fun i h => tokens s i (List.mem_of_mem_take h)

theorem upper {n b} (p : cheap (2*n^2) n b) : Safe n b := by
  intro t
  by_cases h : 2*n^2 ≤ t
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    have u : mass digits (2*n^2+m) (Tail n b) ≤ 10^(2*n^2)*16^m := by
      rw [← prefixCount]
      exact mono (fun _ e => (longPacket p e).2) _
    apply Nat.le_trans (Nat.mul_le_mul_left _ u)
    rw [← Nat.mul_assoc,Nat.pow_add,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have zero (k : Nat) (Q : Tape → Prop)
      (g : ∀ w, Q w → w.length ≠ k) : mass digits k Q = 0 := by
    induction k generalizing Q with
    | zero =>
      rw [mass,ite_eq_right (fun a => g [] a rfl)]
    | succ k ih =>
      rw [mass]
      have a : (fun i => mass digits k (fun w => Q (i::w))) = fun _ => 0 :=
        funext (fun i => ih _ (fun _ t b => g _ t (congrArg Nat.succ b)))
      rw [a]
      rfl
  rw [zero t _ (fun _ e => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge h)
      (longPacket p e).1)),Nat.mul_zero]
  exact Nat.zero_le _

theorem exactQuantile (n : Nat) : Safe n (quantile n) ∧ ∀ b, Safe n b → quantile n ≤ b := by
  obtain ⟨b,h⟩ := caps (2*n^2) n
  exact minimumSpec ⟨b,upper h⟩

end Pipeline

end
end TreeColors
