import ColorRoots

namespace TreeColors
noncomputable section
namespace Abelian
open Vectors

def Budget (d t : Nat) (s : Shape) :=
  (∀ a ∈ s, 0 < a ∧ a ≤ d) ∧ s.sum ≤ d*d*t

def Better (d : Nat) (s t : Shape) := ∃ r, r < d ∧ rank r t < rank r s
def Game (d n m : Nat) :=
  ∃ x : Nat → Shape, (∀ t, n ≤ t → t < m → Budget d t (x t)) ∧
    ∀ a b, n ≤ a → a < b → b < m → Better d (x a) (x b)

def batch (d k : Nat) (s : Shape) := List.replicate k (d+1) ++ s

theorem cap {d t s k} (u : Budget d t s) (a : k ≤ t) :
    Budget (d+1) t (batch d k s) := by
  constructor
  · intro i h
    rcases List.mem_append.mp h with e|e
    · rw [(List.mem_replicate.mp e).2];omega
    exact ⟨(u.1 _ e).1,Nat.le_succ_of_le (u.1 _ e).2⟩
  have val (j) : (batch d j s).sum = (d+1)*j + s.sum := by
    induction j with
    | zero => simp [batch]
    | succ j ih =>
      rw [show batch d (j+1) s = (d+1) :: batch d j s by simp [batch,List.replicate_succ],
        List.sum_cons,ih,Nat.mul_succ]
      omega
  rw [val]
  have c := Nat.add_le_add (Nat.mul_le_mul_left (d+1) a) u.2
  have b : (d+1)*t+d*d*t ≤ (d+1)*(d+1)*t := by
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  exact Nat.le_trans c b

theorem emptyRank {d t s} (h : Budget d t s) : rank d s = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨y,b⟩ := List.forall_mem_cons.mp h.1
    have e := Nat.le_trans (Nat.le_add_left s.sum a)
      (show a+s.sum ≤ d*d*t by rw [← List.sum_cons]; exact h.2)
    rw [rank,ite_eq_right (by omega),ih ⟨b,e⟩]

theorem moreRank (d k s r) (l : r ≤ d) : rank r (batch d k s) = rank r s + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show batch d (k+1) s = (d+1) :: batch d k s by simp [batch,List.replicate_succ],
      rank,ite_eq_left (by omega),ih,Nat.add_assoc]

theorem play {d} (p : ∀ n, Game d n (finish d n)) (k n) (h : k ≤ n+1) :
    let m := repeatOp (finish d) k n
    ∃ x : Nat → Shape, (∀ t, n ≤ t → t < m → Budget (d+1) t (x t) ∧ rank d (x t) < k) ∧
      ∀ a b, n ≤ a → a < b → b < m → Better (d+1) (x a) (x b) := by
  induction k generalizing n with
  | zero =>
    exact ⟨fun _ => [],fun _ l g => False.elim ((Nat.not_lt_of_ge l) g),
      fun _ _ l t v => False.elim (Nat.not_lt_of_ge (Nat.le_trans l (Nat.le_of_lt t)) v)⟩
  | succ k ih =>
    rw [turn]
    let m := finish d n
    have z : n < m := further d n
    obtain ⟨x,c,u⟩ := p n
    obtain ⟨y,e,v⟩ := ih m (by omega)
    let f := fun i => if i < m then batch d k (x i) else y i
    have score (i) (a : n ≤ i) (b : i < m) : rank d (f i) = k := by
      unfold f
      rw [ite_eq_left b,moreRank _ _ _ d (Nat.le_refl _),emptyRank (c _ a b),Nat.zero_add]
    refine ⟨f,?_,?_⟩
    · intro t a b
      by_cases g : t < m
      · refine ⟨?_,by rw [score t a g];omega⟩
        unfold f;rw [ite_eq_left g]
        exact cap (c t a g) (by omega)
      unfold f;rw [ite_eq_right g]
      obtain ⟨x,y⟩ := e t (by omega) b
      exact ⟨x,Nat.lt_succ_of_lt y⟩
    intro a b l r m'
    by_cases q : b < m
    · obtain ⟨j,w,h⟩ := u a b l r q
      refine ⟨j,by omega,?_⟩
      unfold f
      rw [ite_eq_left q,ite_eq_left (by omega),moreRank _ _ _ _ (by omega),
        moreRank _ _ _ _ (by omega)]
      omega
    by_cases j : a < m
    · refine ⟨d,Nat.lt_succ_self _,?_⟩
      rw [score a l j]
      unfold f;rw [ite_eq_right q]
      exact (e b (by omega) m').2
    unfold f
    rw [ite_eq_right q,ite_eq_right j]
    exact v a b (by omega) r m'

theorem strategy (d n : Nat) : Game d n (finish d n) := by
  induction d generalizing n with
  | zero =>
    change Game 0 n (n+1)
    exact ⟨fun _ => [],fun _ _ _ => by simp [Budget],fun _ _ _ _ _ => by omega⟩
  | succ d ih =>
    obtain ⟨x,b,u⟩ := play ih (n+1) n (Nat.le_refl _)
    rw [finish]
    exact ⟨x,fun _ l r => (b _ l r).1,u⟩

theorem length (n : Nat) : finish n n - n ≤ run n := by
  obtain ⟨x,b,u⟩ := strategy n n
  apply (exactRun n).2
  refine ⟨fun i => x (n+i),?_,?_⟩
  · intro i h
    obtain ⟨y,v⟩ := b (n+i) (by omega) (by omega)
    have e : n ≤ n+i := by omega
    refine ⟨fun _ l => (y _ l).1,Nat.le_trans v ?_⟩
    rw [show (n+i)^3 = (n+i)*(n+i)*(n+i) by rw [Nat.pow_succ,Nat.pow_two]]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul e e)
  intro i j a t g
  obtain ⟨r,_,e⟩ := u (n+i) (n+j) (by omega) (by omega) (by omega)
  exact Nat.not_lt_of_ge (obstruct g r) e

theorem lower {n} (l : 4 ≤ n) : PlotScale.unit n < run n := by
  have e := Reactor.payoff l
  have v := length n
  omega

end Abelian

theorem thirtySixthLarge : 256 ≤ thirtySixthEntry :=
  Nat.le_trans thirtyFifthLarge (Nat.le_of_lt thirtySixthWins)

namespace PlotScale
theorem thirtySeventhJump : unit thirtySixthEntry < thirtySeventhEntry :=
  Abelian.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtySixthLarge)
end PlotScale

theorem thirtySeventhWins : thirtySixthEntry < thirtySeventhEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtySixthLarge)) PlotScale.thirtySeventhJump

end
end TreeColors
