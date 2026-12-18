import ClockRoom

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

open TreeColors
attribute [local irreducible] first survey hundredSixthEntry hundredSeventhEntry rerun

def rerunSum (b : Nat) := ((List.range (b+1)).map rerun).sum

theorem collect {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) :
    ∃ y, HasClock y (layers b+200000) ∧ (xs.map rerun).sum ≤ xs.length*y := by
  induction xs with
  | nil => exact ⟨0,l0_25.up (Nat.zero_le _),by simp⟩
  | cons a xs ih =>
    obtain ⟨x,hx,s⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨y,hy,e⟩ := dominates a
    have le := layersMono (h a List.mem_cons_self)
    rw [List.map_cons,List.sum_cons,List.length_cons]
    rcases Nat.le_total x y with l|l
    · refine ⟨y,hy.up (by omega),?_⟩
      have := Nat.le_trans s (Nat.mul_le_mul_left xs.length l)
      rw [Nat.succ_mul]; omega
    · refine ⟨x,hx,?_⟩
      rw [Nat.succ_mul]; omega

theorem summit (b : Nat) :
    ∃ u, HasClock u (layers b+200003) ∧ rerunSum b ≤ u := by
  obtain ⟨y,hy,e⟩ := collect (xs:=List.range (b+1)) (b:=b)
    fun _ h => Nat.le_of_lt_succ (List.mem_range.mp h)
  rw [List.length_range] at e
  have h := layersLarge b
  exact ⟨_, (clockMul (numeral (b+1)) hy).up (by omega),e⟩

/-- Each binary word of length r gets a separate decimal place. -/
def places (r : Nat) := 2^r

def charge (t r : Nat) := (t+r)*10^(places r)

theorem ordered {s t p q : Nat} (le : s ≤ t) (h : p ≤ q) :
    charge s p ≤ charge t q :=
  Nat.mul_le_mul (Nat.add_le_add le h) (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) h))

theorem oneWalk {a b h t : Nat} (ab : a ≤ b) (space : layers b+200030 ≤ h)
    (ht : t ≤ 106*a) : ∃ n ∈ lengths palette h, charge t (rerunSum b) ≤ n := by
  obtain ⟨u,hu,lim⟩ := summit b
  have an := clockMul (numeral 106) (numeral a)
  have r := clockMul (clockSum an hu) (clockPow (numeral 10) (clockTwo hu))
  have c : HasClock (charge (106*a) u) (layers b+200030) := by
    unfold charge places
    have := layersLarge b
    exact r.up (by omega)
  exact ⟨_, c.clock space, ordered ht lim⟩

theorem combined {a b h t : Nat} (ab : a ≤ b) (space : layers b+200030 ≤ h)
    (ht : t ≤ 106*a) : charge t (rerunSum b) < survey h := by
  obtain ⟨n,e,p⟩ := oneWalk ab space ht
  unfold survey
  rw [optimum]
  exact Nat.lt_of_le_of_lt (Nat.le_trans p (costAt e)) Nat.lt_two_pow_self

def archive := rerunSum (rangeEnd hundredSixthEntry)

theorem room {t : Nat} (h : t ≤ 106*hundredSixthEntry) :
    charge t archive < hundredSeventhEntry := by
  unfold archive hundredSeventhEntry
  exact combined (Nat.le_of_lt (within _)) enough h

end
end ReturnLaw.Transfer
