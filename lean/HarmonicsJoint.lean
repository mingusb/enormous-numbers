import HarmonicsProduct

/-! An isolated pulse and a periodic pulse train have the same
initial segment but force different answers at its end. -/
namespace Harmonics
noncomputable section

def pulse (d : Nat) : Stream := fun i => decide (i = d)
def train (d : Nat) : Stream := fun i => decide (i % (d+1) = d)

theorem pulseLine (d) : plays (pulse d) (d+1) [] := by
  intro i
  simp [pulse,mix,show i+(d+1) ≠ d from by omega]

theorem trainLine (d) : plays (train d) (d+1) [0] := by
  intro i
  simp [mix,train,Nat.add_mod_right]

theorem pulseLinear (d) : linear (pulse d) := ⟨_,_,by simp [inside],pulseLine d⟩
theorem trainLinear (d) : linear (train d) := ⟨_,_,by simp [inside],trainLine d⟩

theorem sameWindow {k t p q i} (w : inside k t)
    (h : ∀ j, j < k → p (i+j) = q (i+j)) : mix p i t = mix q i t := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    rw [mix,mix,h j (w j (by simp)),ih (fun j m => w j (by simp [m]))]

theorem forced {k t p q i} (w : inside k t) (a : plays p k t) (b : plays q k t)
    (h : ∀ j, j < k → p (i+j) = q (i+j)) : p (i+k) = q (i+k) :=
  (a i).trans ((sameWindow w h).trans (b i).symm)

theorem startSame {i d : Nat} (h : i < 2*d+1) : pulse d i = train d i := by
  by_cases t : i < d+1
  · simp only [train,pulse,Nat.mod_eq_of_lt t]
  have e : i = i-(d+1)+(d+1) := by omega
  have r : i % (d+1) = i-(d+1) :=
    (congrArg (fun j => j%(d+1)) e).trans
      ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt (by omega)))
  simp [pulse,train,r,show i ≠ d from by omega,show i-(d+1) ≠ d from by omega]

theorem diverge (d : Nat) : pulse d (2*d+1) ≠ train d (2*d+1) := by
  rw [show 2*d+1 = d+(d+1) from by omega]
  simp [pulse,train,Nat.add_mod_right,Nat.mod_eq_of_lt (Nat.lt_succ_self d)]

theorem joint {k t d} (w : inside k t) (a : plays (pulse d) k t) (b : plays (train d) k t) :
    2 * (d+1) ≤ k := by
  apply Nat.le_of_not_gt
  intro hn
  let i := 2*d+1-k
  have e : i+k = 2*d+1 := by unfold i; omega
  have v := forced (i:=i) w a b (fun j l => startSame (by omega))
  rw [e] at v
  exact diverge _ v

theorem solo {k t d p} (w : inside k t) (a : plays p k t)
    (b : ∀ i, i < d → p i = false) (u : p d = true) : d+1 ≤ k := by
  apply Nat.le_of_not_gt
  intro r
  have q : plays (fun _ => false) k t := fun i => (silent t i).symm
  have s := forced (i:=d-k) w a q (fun j h => b _ (by omega))
  rw [Nat.sub_add_cancel (by omega : k ≤ d),u] at s
  contradiction

theorem singles (d) : order (fun p => p = pulse d) = d+1 ∧
    order (fun p => p = train d) = d+1 := by
  have h (p : Stream) : small (fun q => q = p) := ⟨[p],by simp⟩
  have a (p : Stream) (t) (s : inside (d+1) t) (e : plays p (d+1) t)
      (b : ∀ i, i < d → p i = false) (u : p d = true) : order (fun q => q = p) = d+1 := by
    obtain ⟨⟨t',v,g⟩,z⟩ := optimal (h p)
    exact Nat.le_antisymm (z _ ⟨t,s,by rintro _ rfl _; exact e⟩)
      (solo v (g _ rfl ⟨_,_,s,e⟩) b u)
  constructor
  · exact a _ _ (by simp [inside]) (pulseLine d)
      (by intro i l; simp [pulse,Nat.ne_of_lt l]) (by simp [pulse])
  exact a _ _ (by simp [inside]) (trainLine d)
    (by intro i l; simp [train,Nat.mod_eq_of_lt (by omega : i < d+1),Nat.ne_of_lt l])
    (by simp [train,Nat.mod_eq_of_lt (Nat.lt_succ_self d)])

def duo (d : Nat) : Bank := fun p => p = pulse d ∨ p = train d

theorem requires {B d} (h : small B) (u : B (pulse d)) (v : B (train d)) :
    2 * (d+1) ≤ order B := by
  obtain ⟨t,w,a⟩ := (optimal h).1
  exact joint w (a _ u (pulseLinear d)) (a _ v (trainLinear d))

theorem duetExact (d) : order (duo d) = 2 * (d+1) := by
  have h : small (duo d) := ⟨[pulse d,train d],by simp [duo]⟩
  apply Nat.le_antisymm _ (requires h (.inl rfl) (.inr rfl))
  rw [Nat.two_mul]
  apply (optimal h).2
  refine ⟨_,safe (a:=[]) (b:=[0]) (by simp [inside]) (by simp [inside]),?_⟩
  rintro p (rfl|rfl) _
  · exact combined (.inl (pulseLine d))
  exact combined (.inr (trainLine d))

end
end Harmonics
