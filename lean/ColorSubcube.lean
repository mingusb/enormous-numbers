import ColorEdgeBound

namespace TreeColors
open Classical
noncomputable section
namespace Boundary

theorem envelope {x e r : Nat} (u : estimate x e) (a : 2^r ≤ x) (b : x ≤ 2^(r+1)) :
    e + 2^(r+1) ≤ (r+2)*x := by
  rcases u with ⟨rfl,_⟩|⟨p,t⟩
  · have : 0 < 2^r := Nat.pow_pos (by decide)
    omega
  rcases Nat.le_total p (r+1) with l|l
  · have v : ∀ q : Nat, q ≤ r+1 → e + 2^p ≤ (p+1)*x →
        p ≤ q → e + 2^q ≤ (q+1)*x := by
      intro q h a' w
      induction w with
      | refl => exact a'
      | @step j l ih =>
        have g := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show j ≤ r by omega)) a
        specialize ih (by omega)
        rw [Nat.pow_succ,Nat.succ_mul (j+1)]
        omega
    exact v _ (Nat.le_refl _) t l
  have v : ∀ q : Nat, r+1 ≤ q → e + 2^q ≤ (q+1)*x → e + 2^(r+1) ≤ (r+2)*x := by
    intro q w
    induction w with
    | refl => exact fun j => j
    | @step j l ih =>
      intro d
      have y := Nat.le_trans b (Nat.pow_le_pow_right (by decide : 0 < 2) l)
      rw [Nat.pow_succ,Nat.succ_mul (j+1)] at d
      exact ih (by omega)
  exact v _ l t

theorem shaped {x y a b z m : Nat} (u : estimate x a) (v : estimate y b)
    (q : (m+1)*(x+y) ≤ a+b+2*z) (t : x+y = 2^(m+1))
    (l : x ≤ y) (c : z ≤ x) (p : 0 < x) :
    x = 2^m ∧ y = 2^m ∧ z = x ∧ m*x ≤ a := by
  have e := t
  rw [Nat.pow_succ] at e
  have k := envelope v (show 2^m ≤ y by omega) (by omega)
  have r := envelope (r:=m) u
  rw [Nat.succ_mul (m+1),Nat.succ_mul m] at k
  rw [Nat.succ_mul m,Nat.mul_add] at q
  have g : m*x ≤ a := by omega
  have d := lowerBound u p g
  specialize r d (by omega)
  rw [Nat.succ_mul (m+1),Nat.succ_mul m] at r
  omega

inductive Flat : Nat → Nat → Family → Prop
  | point {S : Family} (a : S []) : Flat 0 0 S
  | lock {d m S} (b) (e : vol d (cut (!b) S) = 0)
      (h : Flat d m (cut b S)) : Flat (d+1) m S
  | free {d m S} (b) (e : ∀ w : List Bool, w.length = d → (cut b S w ↔ cut (!b) S w))
      (h : Flat d m (cut b S)) : Flat (d+1) (m+1) S

theorem equal {d S T} (p : ∀ w, S w → T w)
    (e : vol d S = vol d T) (w : List Bool) (l : w.length = d) : S w ↔ T w := by
  subst d
  induction w generalizing S T with
  | nil =>
    by_cases s : S [] <;> by_cases t : T [] <;> simp [vol,s,t] at e ⊢
  | cons b w ih =>
    have a := monotone (S:=cut false S) (T:=cut false T) w.length (fun w => p (false::w))
    have z := monotone (S:=cut true S) (T:=cut true T) w.length (fun w => p (true::w))
    rw [List.length_cons,vol,vol] at e
    exact ih (S:=cut b S) (T:=cut b T) (fun w => p (b::w)) (by cases b <;> omega)

theorem saturated {S d m} (v : vol d S = 2^m) (a : m*vol d S ≤ edges d S) :
    Flat d m S := by
  induction d generalizing S m with
  | zero =>
    have g := Nat.lt_two_pow_self (n:=m)
    by_cases p : S []
    · simp [vol,p] at v
      obtain rfl : m = 0 := by omega
      exact .point p
    simp [vol,p] at v
    omega
  | succ d ih =>
    rw [vol] at v
    rw [vol,edges] at a
    have c := monotone (S:=both S) (T:=cut false S) d (fun _ h => h.1)
    have f := monotone (S:=both S) (T:=cut true S) d (fun _ h => h.2)
    have u := boundary d (cut false S)
    have r := boundary d (cut true S)
    by_cases p : vol d (cut false S) = 0
    · have z : edges d (cut false S) = 0 := by
        rcases u with h|⟨j,h⟩
        · exact h.2
        have g := Nat.lt_two_pow_self (n:=j)
        rw [p,Nat.mul_zero] at h
        omega
      rw [p,Nat.zero_add] at v a
      exact .lock true p (ih v (by omega))
    by_cases t : vol d (cut true S) = 0
    · have z : edges d (cut true S) = 0 := by
        rcases r with h|⟨j,h⟩
        · exact h.2
        have g := Nat.lt_two_pow_self (n:=j)
        rw [t,Nat.mul_zero] at h
        omega
      rw [t,Nat.add_zero] at v a
      exact .lock false t (ih v (by omega))
    have eq (w : List Bool) (l : w.length = d)
        (e : vol d (both S) = vol d (cut false S)) (g : vol d (both S) = vol d (cut true S)) :
        cut false S w ↔ cut true S w :=
      (equal (fun _ h => h.1) e w l).symm.trans (equal (fun _ h => h.2) g w l)
    cases m with
    | zero => rw [Nat.pow_zero] at v;omega
    | succ m =>
      rcases Nat.le_total (vol d (cut false S)) (vol d (cut true S)) with x|x
      · obtain ⟨i,j,w,h⟩ := shaped u r a v x c (by omega)
        exact .free false (fun y l => eq y l w (by omega)) (ih i h)
      rw [Nat.add_comm (vol d (cut false S))] at v a
      rw [Nat.add_comm (edges d (cut false S))] at a
      obtain ⟨i,j,w,h⟩ := shaped r u a v x f (by omega)
      exact .free true (fun y l => (eq y l (by omega) w).symm) (ih i h)

def allBits : Family := fun _ => True
def nothing : Family := fun _ => False
def locked : Nat → Family
  | 0,_ => True
  | _+1,[] => False
  | d+1,b::w => b = false ∧ locked d w

theorem vacant (n) : vol n nothing = 0 ∧ edges n nothing = 0 := by
  induction n with
  | zero => simp [vol,edges,nothing]
  | succ n ih =>
    have g : both nothing = nothing := by funext; simp [both,cut,nothing]
    rw [vol,edges,g]
    change vol n nothing + vol n nothing = _ ∧ edges n nothing + edges n nothing + _ = _
    simp [ih]

theorem whole (n) : vol n allBits = 2^n ∧ edges n allBits = n*2^n := by
  induction n with
  | zero => simp [vol,edges,allBits]
  | succ n ih =>
    have g : both allBits = allBits := by funext; simp [both,cut,allBits]
    rw [vol,edges,g]
    change vol n allBits + vol n allBits = _ ∧
      edges n allBits + edges n allBits + _ = _
    rw [ih.1,ih.2,Nat.pow_succ,Nat.succ_mul n,Nat.mul_assoc n (2^n) 2 |>.symm]
    omega

theorem slice (n d) : vol (n+d) (locked d) = 2^n ∧ edges (n+d) (locked d) = n*2^n := by
  induction d with
  | zero => exact whole n
  | succ d ih =>
    have g : both (locked (d+1)) = nothing := by funext; simp [both,cut,locked,nothing]
    have h : cut false (locked (d+1)) = locked d := by funext; simp [cut,locked]
    have v : cut true (locked (d+1)) = nothing := by funext; simp [cut,locked,nothing]
    rw [← Nat.add_assoc,vol,edges,g,h,v]
    simp [ih,vacant]

theorem sharp (m) : needed m = 2^m := by
  have t := slice m m
  have e : survives m (2^m) := ⟨locked m,t.1,Nat.pow_pos (by decide),Nat.le_of_eq t.2.symm⟩
  have a := minimumSpec (P:=survives m) ⟨_,e⟩
  exact Nat.le_antisymm (a.2 _ e) (price a.1)
end Boundary

theorem sixtyThirdLarge : 256 ≤ sixtyThirdEntry :=
  Nat.le_trans sixtySecondLarge (Nat.le_of_lt sixtyThirdWins)

namespace PlotScale
theorem sixtyFourthJump :
    repeatOp unit (Beacons.chain sixtyThirdEntry) sixtyThirdEntry < sixtyFourthEntry := by
  rw [sixtyFourthEntry,Boundary.cost,Boundary.sharp]
  exact Nat.lt_trans (Beacons.lower sixtyThirdLarge) Nat.lt_two_pow_self
end PlotScale

theorem sixtyFourthWins : sixtyThirdEntry < sixtyFourthEntry := by
  have h := sixtyThirdLarge
  have b : sixtyThirdEntry < Beacons.chain sixtyThirdEntry := Beacons.ahead h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Beacons.chain sixtyThirdEntry))
    PlotScale.sixtyFourthJump

end
end TreeColors
