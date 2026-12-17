import ColorRevisionsBound

namespace TreeColors
noncomputable section
namespace Register

def atSlot (z b i : Nat) := z % (b*(i+1)+1)
structure Row where
  level : Nat
  start : Nat
  times : Nat
  out : Nat

abbrev Table := Nat → Row
def decode (z b : Nat) : Table := fun i =>
  ⟨atSlot z b (4*i),atSlot z b (4*i+1),
   atSlot z b (4*i+2),atSlot z b (4*i+3)⟩

def legal (T : Table) (i : Nat) : Row → Prop
  | ⟨_,s,0,u⟩ => s ≤ u
  | ⟨0,s,k+1,u⟩ => ∃ j < i, ∃ v, T j = ⟨0,s,k,v⟩ ∧ v+v ≤ u
  | ⟨d+1,s,k+1,u⟩ => ∃ j < i, ∃ l < i, ∃ v w,
      T j = ⟨d+1,s,k,v⟩ ∧ T l = ⟨d,v,v+1,w⟩ ∧ w ≤ u
def sound (T : Table) (m : Nat) := ∀ i, i < m → legal T i (T i)
def certifies (n z : Nat) := ∃ b ≤ z, ∃ i ≤ z,
  sound (decode z b) (i+1) ∧ ∃ u, decode z b i = ⟨n,n,1,u⟩
def bits (n) := minimum (fun k => ∃ z, z < 2^k ∧ certifies n z)

end Register

def fiftySixthEntry := Register.bits fiftyFifthEntry

namespace Register
open Ratio

theorem translate {a m : Nat} (cp : Nat.Coprime a m) (p : 0 < m) (x y : Nat) :
    ∃ t, (x+a*t)%m = y%m := by
  let f := fun i => (x+a*i)%m
  have inj : ((List.range m).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ v l e
    have r : x+a*j = x+a*i+a*(j-i) := by
      rw [Nat.mul_sub];have := Nat.mul_le_mul_left a (Nat.le_of_lt l);omega
    change (x+a*i)%m = (x+a*j)%m at e
    rw [r] at e
    have q : m ∣ a*(j-i) := by
      obtain ⟨u,v,h⟩ := Nat.mod_eq_mod_iff.mp e
      have w : a*(j-i) = u*m-v*m := by omega
      rw [w]
      exact Nat.dvd_sub (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
    have g := Nat.le_of_dvd (show 0 < j-i by omega) (cp.symm.dvd_of_dvd_mul_left q)
    have := List.mem_range.mp v
    omega
  apply Classical.byContradiction
  intro h
  have dis : y%m ∉ (List.range m).map f := by
    intro v
    obtain ⟨t,_,e⟩ := List.mem_map.mp v
    exact h ⟨t,e⟩
  have e := List.nodup_cons.mpr ⟨dis,inj⟩
  have u : (y%m :: (List.range m).map f).length ≤ (List.range m).length := by
    apply e.length_le_of_subset
    intro v t
    rcases List.mem_cons.mp t with rfl|s
    · exact List.mem_range.mpr (Nat.mod_lt _ p)
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp s
    exact List.mem_range.mpr (Nat.mod_lt _ p)
  simp at u;omega

theorem chinese {N k : Nat} (l : k ≤ slots N) (f : Rate) (u : ∀ i, i < k → f i < reg N i) :
    ∃ x a, 0 < a ∧ (∀ i, i < k → x % reg N i = f i ∧ reg N i ∣ a) ∧
      ∀ j, k ≤ j → j < slots N → Nat.Coprime a (reg N j) := by
  induction k with
  | zero => exact ⟨0,1,by decide,by simp,fun _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨x,a,p,h,v⟩ := ih (by omega) (fun i t => u i (by omega))
    have g := big N k
    obtain ⟨t,e⟩ := translate (v k (Nat.le_refl _) l) (by omega) x (f k)
    rw [Nat.mod_eq_of_lt (u k (by omega))] at e
    refine ⟨x+a*t,a*reg N k,Nat.mul_pos p (by omega),?_,?_⟩
    · intro i r
      by_cases b : i=k
      · subst i;exact ⟨e,Nat.dvd_mul_left ..⟩
      obtain ⟨s,q⟩ := h i (by omega)
      refine ⟨?_,Nat.dvd_trans q (Nat.dvd_mul_right ..)⟩
      rw [← s]
      obtain ⟨d,w⟩ := Nat.dvd_trans q (Nat.dvd_mul_right a t)
      rw [w,Nat.add_mul_mod_self_left]
    exact fun j r w => (v j (by omega) w).mul_left (relativelyPrime (by omega) w)

theorem encode (f : Rate) (k : Nat) :
    ∃ z b, k ≤ z ∧ b ≤ z ∧ ∀ i, i < k → atSlot z b i = f i := by
  obtain ⟨m,v⟩ := Machine.boundOn (List.range k) (fun i j => j = f i)
    (fun _ _ _ a b => a.trans b.symm)
  let N := k+m
  let b := fact (slots N)
  have l : k ≤ slots N := by unfold slots N;omega
  have p : 0 < slots N := by unfold slots;omega
  have q : slots N ≤ b := Nat.le_of_dvd (factPos _) (divides p (Nat.le_refl _))
  have u (i) (r : i < k) : f i < reg N i := by
    have a := v i (List.mem_range.mpr r) _ rfl
    have s : m ≤ b := Nat.le_trans (show m ≤ slots N by unfold slots N;omega) q
    exact Nat.lt_succ_of_le (Nat.le_trans a (Nat.le_trans s (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  obtain ⟨x,a,r,h,_⟩ := chinese l f u
  have w : b ≤ x+a*b := Nat.le_trans (Nat.le_mul_of_pos_left _ r) (Nat.le_add_left ..)
  refine ⟨_,b,Nat.le_trans l (Nat.le_trans q w),w,?_⟩
  intro i s
  change (x+a*b)%reg N i = f i
  obtain ⟨g,d⟩ := h i s
  obtain ⟨t,o⟩ := Nat.dvd_trans d (Nat.dvd_mul_right a b)
  rw [o,Nat.add_mul_mod_self_left,g]

def flatten (T : Table) (i : Nat) :=
  let r := T (i/4)
  if i%4 = 0 then r.level else if i%4 = 1 then r.start else if i%4 = 2 then r.times else r.out

theorem capture (T : Table) (m : Nat) :
    ∃ z b, m ≤ z ∧ b ≤ z ∧ Agree m (decode z b) T := by
  obtain ⟨z,b,p,q,u⟩ := encode (flatten T) (4*m)
  refine ⟨z,b,by omega,q,?_⟩
  intro i h
  rw [decode,u _ (by omega),u _ (by omega),u _ (by omega),u _ (by omega)]
  simp [flatten,show (4*i+1)/4=i by omega,show (4*i+2)/4=i by omega,
    show (4*i+3)/4=i by omega,show (4*i+1)%4=1 by omega,show (4*i+2)%4=2 by omega,
    show (4*i+3)%4=3 by omega]

end Register

end
end TreeColors
