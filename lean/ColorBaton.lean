import ColorChorus

namespace TreeColors
noncomputable section
namespace Chorus

def baton (w : Nat) : Score := fun i s x y =>
  if i < s then x+1 = w ∧ y = 0 else if i = s then y = x+1 else y = x

def tail (x : Rate) : Rate := fun i => x (i+1)
def put (x : Nat) (u : Rate) : Rate
  | 0 => x
  | i+1 => u i

def value (w : Nat) : Nat → Rate → Nat
  | 0,_ => 0
  | d+1,x => x 0 + w * value w d (tail x)

variable {w d : Nat} {x y : Rate}

theorem fitTail (h : fits (d+1) w x) : fits d w (tail x) :=
  fun i l => h (i+1) (Nat.succ_lt_succ l)

theorem fitPut {u : Nat} (a : u < w) (h : fits d w x) : fits (d+1) w (put u x) := by
  rintro (_|i) p
  · exact a
  exact h _ (Nat.lt_of_succ_lt_succ p)

theorem bound (h : fits d w x) : value w d x < w^d := by
  induction d generalizing x with
  | zero => simp [value]
  | succ d ih =>
    have b := Nat.mul_le_mul_left w (show value w d (tail x)+1 ≤ w^d from ih (fitTail h))
    have a := h 0 (Nat.succ_pos _)
    rw [value,Nat.pow_succ']
    rw [Nat.mul_succ] at b
    omega

theorem same (h : Agree d x y) : value w d x = value w d y := by
  induction d generalizing x y with
  | zero => rfl
  | succ d ih =>
    rw [value,value,h 0 (Nat.succ_pos _),ih (x:=tail x) (y:=tail y)
      (fun i p => h (i+1) (Nat.succ_lt_succ p))]

theorem addOne (e : beat (baton w) d w d x y) : value w d y = value w d x + 1 := by
  induction d generalizing x y with
  | zero => obtain ⟨_,_,s,h,_⟩ := e;omega
  | succ d ih =>
    obtain ⟨u,v,s,h,t⟩ := e
    have b := t 0 (Nat.succ_pos _) (by omega)
    rw [value,value]
    cases s with
    | zero =>
      simp [baton] at b
      have r : Agree d (tail y) (tail x) := by
        intro i l
        simpa [baton,tail] using t (i+1) (by omega) (by omega)
      rw [same r,b];omega
    | succ s =>
      simp [baton] at b
      have g : beat (baton w) d w d (tail x) (tail y) := by
        refine ⟨fitTail u,fitTail v,s,by omega,?_⟩
        intro i l _
        simpa [baton,tail] using t (i+1) (by omega) (by omega)
      rw [ih g,Nat.mul_succ];omega

theorem next (a : fits d w x) (p : value w d x+1 < w^d) :
    ∃ y, beat (baton w) d w d x y := by
  induction d generalizing x with
  | zero => simp [value] at p
  | succ d ih =>
    by_cases b : x 0+1 < w
    · refine ⟨_,a,fitPut b (fitTail a),0,Nat.succ_pos _,?_⟩
      rintro (_|i) _ _
      · simp [baton,put]
      simp [baton,put,tail]
    have z := a 0 (Nat.succ_pos _)
    have l : value w d (tail x)+1 < w^d := by
      apply Nat.lt_of_not_ge
      intro r
      have h := Nat.mul_le_mul_left w r
      rw [value,Nat.pow_succ'] at p
      rw [Nat.mul_succ] at h
      omega
    obtain ⟨v,_,u,s,c,t⟩ := ih (fitTail a) l
    refine ⟨_,a,fitPut (show 0 < w by omega) u,s+1,by omega,?_⟩
    rintro (_|i) e _
    · simp [baton,put];omega
    simpa [baton,put,tail] using t i (by omega) (by omega)

theorem minimal (p : 0 < w) : conflict (baton w) d w := by
  constructor
  · rintro ⟨z,h⟩
    have grow (k) : k ≤ value w d (z k) := by
      induction k with
      | zero => omega
      | succ k ih => rw [addOne (h k)];omega
    exact Nat.not_lt_of_ge (grow _) (bound (h (w^d)).1)
  intro i l
  let Good := {x : Rate // fits d w x}
  have live (x : Good) : ∃ y : Good, beat (baton w) d w i x.val y.val := by
    let Q := fun j => j = i ∨ x.val j + 1 < w
    obtain ⟨s,u,r⟩ := naturalsLeast Q ⟨i,Or.inl rfl⟩
    have v := r i (Or.inl rfl)
    let y := fun j => if j < s then 0 else if j = s ∧ j ≠ i then x.val j+1 else x.val j
    have b : fits d w y := by
      intro j h
      unfold y
      split
      · exact p
      split
      · unfold Q at u;grind
      exact x.property _ h
    refine ⟨⟨y,b⟩,x.property,b,s,by omega,?_⟩
    intro j h a
    change baton w j s (x.val j) (y j)
    by_cases t : j < s
    · have g := x.property j h
      have u' : ¬ Q j := fun c => Nat.not_le_of_gt t (r j c)
      simp [baton,y,t]
      exact Nat.le_antisymm g (Nat.le_of_not_gt (fun e => u' (Or.inr e)))
    simp [baton,y,t,a]
  let f := fun x => Classical.choose (live x)
  let a : Good := ⟨fun _ => 0,fun _ _ => p⟩
  exact ⟨fun k => (repeatOp f k a).val,fun k => Classical.choose_spec (live _)⟩

theorem play (k : Nat) (h : fits d w x) (g : value w d x + k < w^d) :
    ∃ z : Nat → Rate, z 0 = x ∧ ∀ t, t < k → beat (baton w) d w d (z t) (z (t+1)) := by
  induction k generalizing x with
  | zero => exact ⟨fun _ => x,rfl,fun _ p => False.elim (Nat.not_lt_zero _ p)⟩
  | succ k ih =>
    obtain ⟨y,b⟩ := next h (by omega)
    obtain ⟨z,e,v⟩ := ih b.2.1 (by rw [addOne b];omega)
    refine ⟨fun t => match t with | 0 => x | j+1 => z j,rfl,?_⟩
    rintro (_|t) l
    · exact show beat (baton w) d w d x (z 0) from e.symm ▸ b
    exact v _ (by omega)

theorem possible (p : 0 < w) {k} (h : k < w^d) : lasts (baton w) d w k := by
  have u (r) : value w r (fun _ => 0) = 0 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [value,show tail (fun _ => 0) = (fun _ => 0) by rfl,ih,Nat.mul_zero]
  obtain ⟨z,_,v⟩ := play k (x:=fun _ => 0) (w:=w) (d:=d) (fun _ _ => p) (by rw [u];omega)
  exact ⟨z,v⟩

theorem sharp {n} (h : 64 ≤ n) : limit n = Machine.best n ^ n := by
  have a := Machine.bestSpec (by omega : 2 ≤ n)
  have b := Machine.lower h
  have p : 0 < Machine.best n := Nat.lt_of_le_of_lt (Nat.zero_le _) b
  have q : 0 < Machine.best n ^ n := Nat.pow_pos p
  unfold limit
  have endAt (w) (e : Machine.Output n w) (T) (l : conflict T n w) :
      ¬lasts T n w (Machine.best n ^ n) :=
    fun s => Nat.not_lt_of_ge (Nat.pow_le_pow_left (a.2 w e) n) (short l.1 s q)
  obtain ⟨z,t⟩ := minimumSpec (P:=fun k =>
    ∀ w, Machine.Output n w → ∀ T, conflict T n w → ¬lasts T n w k) ⟨_,endAt⟩
  exact Nat.le_antisymm (t _ endAt) (Nat.le_of_not_gt (fun r =>
    z _ a.1 _ (minimal p) (possible p r)))

theorem lower {n} (h : 64 ≤ n) :
    repeatOp PlotScale.unit (PlotScale.unit n) n < limit n := by
  rw [sharp h]
  have m := Machine.lower h
  have p : 0 < Machine.best n := Nat.lt_of_le_of_lt (Nat.zero_le _) m
  exact Nat.lt_of_lt_of_le m (by simpa using Nat.pow_le_pow_right p (by omega : 1 ≤ n))

end Chorus

theorem fiftyThirdLarge : 256 ≤ fiftyThirdEntry :=
  Nat.le_trans fiftySecondLarge (Nat.le_of_lt fiftyThirdWins)

namespace PlotScale
theorem fiftyFourthJump : repeatOp unit (unit fiftyThirdEntry) fiftyThirdEntry < fiftyFourthEntry :=
  Chorus.lower (Nat.le_trans (by decide) fiftyThirdLarge)
end PlotScale

theorem fiftyFourthWins : fiftyThirdEntry < fiftyFourthEntry := by
  have h : 4 ≤ fiftyThirdEntry := Nat.le_trans (by decide) fiftyThirdLarge
  exact Nat.lt_trans (PlotScale.steps h (Nat.lt_trans (by omega) (PlotScale.rise h)))
    PlotScale.fiftyFourthJump

end
end TreeColors
