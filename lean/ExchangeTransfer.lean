import ExchangeConnection

namespace Exchanges
open Classical
noncomputable section

open Parity (Point natKey bank width pool trace)
attribute [local irreducible] rounds lenses checks Parity.depth Caucus.rounds width

theorem transfer {i j u} {g : Locks.Gate} {p : Parity.Tensor}
    (v : Spectrum.binary g) (r : pool Parity.depth p) (h : trace p j = true)
    (w : g i j) (e : hue rounds (start i) = hue rounds (start u)) :
    ∃ k, trace p k = true ∧ g u k := by
  rw [trace,decide_eq_true_eq] at h
  obtain ⟨z,t⟩ := h
  let q : Point := (fun _ => natKey j,z)
  let x := locate rear (start i) q
  have a : away opening (start i) x := permitted (by
    refine ⟨?_,by simp⟩
    intro i b
    exact False.elim (b (List.mem_finRange _)))
  have b : opening.length ≤ 18 := lengthRoutes _ _ _
  obtain ⟨y,d,m⟩ := follow (n:=18*Parity.depth) opening
    (earlier e (Nat.le_trans (Nat.add_le_add_left b _) allowance)) a
  have xq : showAt rear x = q := located rearOk _ _
  have eq (k) : (showAt rear x).1 k = natKey j := by rw [xq]
  have f := rearSlot eq
  have linkedX : linked g (showAt front x) :=
    ⟨⟨j,f⟩,(Caucus.result (frontSlot (x:=x) (zeroAt i)) f).mpr w⟩
  obtain ⟨⟨k,hk⟩,bq⟩ := (translation (circuit v) front frontOk x y m).mp linkedX
  refine ⟨k,?_,(Caucus.result (frontSlot (x:=y) (i:=u) (fixedZero d).symm) hk).mp bq⟩
  have g (l) := (agrees m (rear l) (rear 0)).mp ((getSlot eq l).trans (getSlot eq 0).symm)
  have zt := (translation r rear rearOk x y m).mp (by rw [xq];exact t)
  have one := sameRear hk g
  rw [trace,decide_eq_true_eq]
  refine ⟨(showAt rear y).2,?_⟩
  rw [← one]
  exact zt

theorem identified {H : Nat → Nat} (a : Spectrum.binary (fun i j => i ≤ H j))
    {x : Parity.Row} (f : bank x) {n j} (b : Parity.short n x) (t : x j = true) :
    ∀ i, i ≤ H j → eligible i := by
  obtain ⟨p,u,rfl⟩ := f
  obtain ⟨m,v⟩ := Parity.ceil H (List.range n)
  intro i w
  refine ⟨m,?_⟩
  intro k e
  obtain ⟨l,c,z⟩ := transfer a u t w e.symm
  have h : l < n := Nat.lt_of_not_ge fun h => Bool.noConfusion (c.symm.trans (b l h))
  exact Nat.lt_of_le_of_lt z (v l (List.mem_range.mpr h))

theorem among {H : Nat → Nat} (a : Spectrum.binary (fun i j => i ≤ H (2^(j+1))))
    (h : 0 < width bank) :
    ∀ i, i ≤ H (2^width bank) → eligible i := by
  obtain ⟨b,w⟩ := Parity.attained Parity.cutoff
  generalize width bank = m at *
  cases m with
  | zero => contradiction
  | succ k =>
    obtain ⟨x,u,t,z⟩ := Parity.lastBit b (fun h => Nat.not_succ_le_self k (w _ h))
    exact identified a u t z

end
end Exchanges
