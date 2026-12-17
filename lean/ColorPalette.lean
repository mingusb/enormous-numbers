import ColorChannels

namespace TreeColors
noncomputable section
namespace Channels

variable {d k m : Nat}

def paint (u : Nat) : Paint := fun l => minimum (fun x => x ∈ l ∨ x = u)
theorem first (u l) :
    (paint u l ∈ l ∨ paint u l = u) ∧ paint u l ≤ u ∧ ∀ x ∈ l, paint u l ≤ x := by
  obtain ⟨a,b⟩ := minimumSpec (P:=fun x => x ∈ l ∨ x = u) ⟨u,Or.inr rfl⟩
  exact ⟨a,b _ (Or.inr rfl),fun x h => b x (Or.inl h)⟩

theorem achieves (p : 0 < k) (e : 2*k ≤ d) :
    assigns d k (d-2*k+2) (paint (d-2*k+1)) := by
  let u := d-2*k+1
  constructor
  · exact fun l _ => Nat.lt_succ_of_le (first u l).2.1
  intro l r a b c g
  have i := first u l
  have j := first u r
  change paint u l = paint u r at g
  by_cases h : paint u l = u
  · have v : (l++r).Nodup :=
      List.nodup_append.mpr ⟨a.1,b.1,fun x w y s f => c x w (f.symm ▸ s)⟩
    have t (x) (w : x ∈ l++r) : u ≤ x ∧ x < d := by
      rcases List.mem_append.mp w with m|m
      · exact ⟨h ▸ i.2.2 x m,a.2.2 _ m⟩
      exact ⟨(g.symm.trans h) ▸ j.2.2 x m,b.2.2 _ m⟩
    have z : (List.range u ++ (l++r)).Nodup :=
      List.nodup_append.mpr ⟨List.nodup_range,v,fun x w y s =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.mem_range.mp w) (t _ s).1)⟩
    have q : List.range u ++ (l++r) ⊆ List.range d := by
      intro x w
      apply List.mem_range.mpr
      rcases List.mem_append.mp w with y|y
      · have := List.mem_range.mp y
        unfold u at *;omega
      exact (t _ y).2
    have o := z.length_le_of_subset q
    simp only [List.length_append,List.length_range] at o
    have := a.2.1
    have := b.2.1
    unfold u at o;omega
  have f := i.1.resolve_right h
  rw [g] at f
  exact c _ f (j.1.resolve_right (by rw [← g];exact h))

theorem exactCount (p : 0 < k) (e : 2*k ≤ d) : count d k = d-2*k+2 := by
  obtain ⟨⟨C,c⟩,q⟩ := minimumSpec (P:=fun m => ∃ f, assigns d k m f)
    ⟨_,_,achieves p e⟩
  have a := lower c
  unfold count
  exact Nat.le_antisymm (q _ ⟨_,achieves p e⟩) (by omega)

theorem many {n} (h : 64 ≤ n) :
    repeatOp PlotScale.unit (Machine.best n) n < price n := by
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have z := Intervals.exponential (by omega : 4 ≤ n) g (Machine.best n-1)
  rw [show Machine.best n-1+1 = Machine.best n by omega] at z
  have j := Dial.span h
  let w := repeatOp PlotScale.unit (Machine.best n) n
  have v : n < w := PlotScale.steps (by omega) (by omega)
  have a : 3*w ≤ 2^w := by
    have q (x) (p : 4 ≤ x) : 3*x ≤ 2^x := by
      induction p with
      | refl => decide
      | step u ih => have := Nat.pow_le_pow_right (by decide : 0 < 2) u;rw [Nat.pow_succ];omega
    exact q w (by omega)
  unfold w at a
  unfold price
  rw [exactCount (by omega) (by omega)]
  omega

end Channels

theorem fiftySixthLarge : 256 ≤ fiftySixthEntry :=
  Nat.le_trans fiftyFifthLarge (Nat.le_of_lt fiftySixthWins)

namespace PlotScale
theorem fiftySeventhJump :
    repeatOp unit (Machine.best fiftySixthEntry) fiftySixthEntry < fiftySeventhEntry :=
  Channels.many (Nat.le_trans (by decide) fiftySixthLarge)
end PlotScale

theorem fiftySeventhWins : fiftySixthEntry < fiftySeventhEntry := by
  have h := fiftySixthLarge
  have b : fiftySixthEntry < Machine.best fiftySixthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fiftySixthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fiftySixthEntry))
    PlotScale.fiftySeventhJump

end
end TreeColors
