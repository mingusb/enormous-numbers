import ColorSubspace

namespace TreeColors
open Classical
noncomputable section
namespace Binary
open Ramsey

variable {n k m L d : Nat}

theorem selectRows {g : Rate} (u : Increases g) (h : 0 < k) (b : g (k-1) < m) :
    ∃ B : Basis k m, B.pos = g := by
  let c := fun i => if t : ∃ j, j < k ∧ g j = i then 2^(choose t) else 0
  have hit (j) (z : j < k) : c (g j) = 2^j := by
    have e : ∃ t, t < k ∧ g t = g j := ⟨j,z,rfl⟩
    have l := (choose_spec e).2
    have r : choose e = j := Nat.le_antisymm
      (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (u a) l.symm))
      (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (u a) l))
    unfold c
    rw [dite_eq_left e,r]
  have small (i) (_ : i < m) : c i < 2^k := by
    unfold c
    split
    · rename_i t
      exact up (choose_spec t).1
    exact Nat.pow_pos (by decide)
  have early (j) (_ : j < k) (i) (t : i < g j) : c i < 2^j := by
    unfold c
    split
    · rename_i a
      exact up (reflect u (by rw [(choose_spec a).2];exact t))
    exact Nat.pow_pos (by decide)
  exact ⟨⟨c,g,small,fun _ l => Nat.lt_of_le_of_lt (weak u (by omega)) b,hit,early⟩,rfl⟩

def Basis.axis (A : Basis m L) : Rate := fun i => if i < m then A.pos i else L+i

theorem Basis.grows (A : Basis m L) : Increases A.axis := by
  intro i j h
  unfold axis
  by_cases y : j < m
  · rw [ite_eq_left (by omega),ite_eq_left y]
    exact A.ordered h y
  rw [ite_eq_right y]
  split
  · have t := A.fits i ‹_›;omega
  omega

def Match (k : Nat) (w : Alphabet.Word) (v : Alphabet.Word) :=
  ∃ A : Basis k w.length, chunk w.length A.col = w ∧ chunk k A.pos = v

theorem locate (A : Basis k L) : Match k (chunk L A.col) (chunk k A.pos) := by
  unfold Match
  generalize e : chunk L A.col = w
  have h : w.length = L := by rw [← e,lengthChunk]
  rw [h]
  exact ⟨A,e,rfl⟩

theorem same {w u v} (s : Match k w u) (t : Match k w v) : u = v := by
  obtain ⟨A,e,rfl⟩ := s
  obtain ⟨B,f,rfl⟩ := t
  have a (X Y : Basis k w.length) (p : chunk w.length X.col = chunk w.length Y.col)
      (i) (l : i < k) : Y.pos i ≤ X.pos i := by
    apply Nat.le_of_not_gt
    intro z
    have r := Y.early i l _ z
    have b := X.fits i l
    rw [← KeySet.atIndex Y.col b,← p,KeySet.atIndex _ b,X.pivot i l] at r
    exact Nat.lt_irrefl _ r
  exact KeySet.sameChunk (fun i l =>
    Nat.le_antisymm (a B A (f.trans e.symm) i l) (a A B (e.trans f.symm) i l))

def paint (C : Paint) (k : Nat) : Paint := fun w =>
  if h : ∃ v, Match k w v then C (choose h) else 0

theorem fromRamsey (a : 0 < k) (b : 0 < d) : Ramsey.run n k d ≤ run n k d := by
  obtain ⟨C,z,h⟩ := (Ramsey.exactRun (n:=n) a b).1
  apply (exactRun n k b).2
  refine ⟨paint C k,fun w => ?_,?_⟩
  · unfold paint;split
    · exact z _
    exact b
  rintro ⟨m,L,A,e,u,c,v⟩
  apply h
  have w : demand n k A.axis = m := by
    rw [demand,Basis.axis,ite_eq_left (by omega)];omega
  refine ⟨A.axis,A.grows,?_,c,?_⟩
  · rw [w,Basis.axis,ite_eq_left (by omega)]
    exact Nat.lt_trans (A.fits _ (by omega)) e
  intro g l r
  rw [w] at r
  obtain ⟨B,y⟩ := selectRows l a r
  have t : Match k (image B A) (chunk k (A.axis ∘ g)) := by
    have eq : chunk k (A.axis ∘ g) = chunk k (compose B A).pos := by
      apply KeySet.sameChunk
      intro i b
      change A.axis (g i) = A.pos (B.pos i)
      rw [← y,Basis.axis,ite_eq_left (B.fits i b)]
    rw [eq]
    exact locate (compose B A)
  have l := v B
  have m : ∃ u, Match k (image B A) u := ⟨_,t⟩
  rwa [paint,dite_eq_left m,same (choose_spec m) t] at l

theorem lower {n} (p : 4 ≤ n) : PlotScale.unit n < run n n n :=
  Nat.lt_of_lt_of_le (Vectors.above n p) (Nat.le_trans
    (Ramsey.fromVector (by omega : 0 < n) (by omega : 2 ≤ n)) (fromRamsey (by omega) (by omega)))

end Binary

theorem thirtyThirdLarge : 256 ≤ thirtyThirdEntry :=
  Nat.le_trans thirtySecondLarge (Nat.le_of_lt thirtyThirdWins)

namespace PlotScale
theorem thirtyFourthJump : unit thirtyThirdEntry < thirtyFourthEntry :=
  Binary.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtyThirdLarge)
end PlotScale

theorem thirtyFourthWins : thirtyThirdEntry < thirtyFourthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtyThirdLarge)) PlotScale.thirtyFourthJump

end
end TreeColors
