import ColorDisplay

namespace TreeColors
open Classical
noncomputable section
namespace Partite

variable {X : Type} {n k : Nat} {L : List X} {G : Links X}

def options (L : List X) : Nat → List (List X)
  | 0 => [[]]
  | k+1 => L.flatMap fun x => (options L k).map (x :: ·)

theorem total (L : List X) (k) : (options L k).length = L.length^k := by
  induction k with
  | zero => simp [options]
  | succ k ih =>
    rw [options,List.length_flatMap,Nat.pow_succ,Nat.mul_comm]
    simp [ih,List.map_const']

theorem pack (p : Nat → X) (g : ∀ j, p j ∈ L) (l : List Nat) :
    l.map p ∈ options L l.length := by
  induction l with
  | nil => simp [options]
  | cons i l ih =>
    rw [List.length_cons,options]
    exact List.mem_flatMap.mpr ⟨_,g i,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem crossing (a : 0 < n) (h : Shows n k L G) (d : Nat) (pos : 0 < d)
    (wide : d+d ≤ n) : 2^(d*d) ≤ L.length^(d+d) := by
  obtain ⟨f,_,_,_,w⟩ := h (fun _ _ _ _ => 0) (fun _ _ _ _ => a)
  let H := fun (z i j : Nat) => z.testBit ((j-d)+d*i) = true
  let p := fun z => choose (w (H z))
  let rows := fun z => (List.range (d+d)).map (p z)
  have recover {x y : Nat} (eq : rows x = rows y) (i j) (li : i < d) (lj : j < d) :
      H x i (d+j) ↔ H y i (d+j) := by
    have r := List.map_inj_left.mp eq
    have u (z) := ((choose_spec (w (H z))).2 i (d+j) (by omega) (by unfold Ramsey.demand;omega)).1
    have vx := u x
    dsimp only [p] at r
    rw [r i (List.mem_range.mpr (by omega)), r (d+j) (List.mem_range.mpr (by omega))] at vx
    exact vx.symm.trans (u y)
  have nodup : ((List.range (2^(d*d))).map rows).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro x y hx hy lt eq
    apply Nat.ne_of_lt lt
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : i < d*d
    · have v := recover eq (i/d) (i%d) ((Nat.div_lt_iff_lt_mul pos).mpr e) (Nat.mod_lt _ pos)
      unfold H at v
      rw [Nat.add_sub_cancel_left,Nat.mod_add_div] at v
      exact Bool.eq_iff_iff.mpr v
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt e)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (List.mem_range.mp hx) b),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (List.mem_range.mp hy) b)]
  have ub : ((List.range (2^(d*d))).map rows).length ≤ (options L (d+d)).length := by
    apply nodup.length_le_of_subset
    intro x m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    simpa [rows] using pack (p z) (choose_spec (w (H z))).1 (List.range (d+d))
  simpa [total] using ub

theorem perPart (a : 4 ≤ n) (h : Shows n k L G) : 2^(n/4) ≤ L.length := by
  let d := 2*(n/4)
  have p : 0 < d := by unfold d;omega
  have w := crossing (by omega : 0 < n) h d p (by unfold d;omega)
  have c : d*d = n/4*(d+d) := by
    rw [← Nat.two_mul d]
    unfold d
    ac_rfl
  rw [c,Nat.pow_mul] at w
  exact Nat.le_of_not_gt (fun s => Nat.not_le_of_gt (Nat.pow_lt_pow_left s (by omega)) w)

theorem product (a : 4 ≤ n) : (Ramsey.run n 2 n + 1) * 2^(n/4) ≤ size n := by
  obtain ⟨k,X,L,G,_,e,w⟩ := (least (by omega : 0 < n)).1
  obtain ⟨C,t,r⟩ := (Ramsey.exactRun (n:=n) (by decide : 0 < 2) (by omega : 0 < n)).1
  have b : Ramsey.run n 2 n < k := by
    apply Nat.lt_of_not_ge
    intro u
    obtain ⟨f,l,s,c,g⟩ := w (fun i j _ _ => C [i,j]) (fun _ _ _ _ => t _)
    obtain ⟨m,_,p⟩ := g (fun _ _ => True)
    exact r ⟨f,l,Nat.lt_of_lt_of_le s u,c,
      fun z inc last => (p (z 0) (z 1) (inc (by decide)) last).2 trivial⟩
  rw [← e]
  exact Nat.mul_le_mul b (perPart a w)

end Partite

end
end TreeColors
