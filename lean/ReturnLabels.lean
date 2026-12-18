import ReturnPlaces

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

open Dovetail

/-- Number decimal places starting at one. The first bit is least significant. -/
def label (t : Tape) := pack t + 1

theorem labelBound {t : Tape} {n} (e : t.length = n) :
    0 < label t ∧ label t ≤ ReturnLaw.Transfer.places n := by
  rw [← e]
  exact ⟨Nat.succ_pos _,Nat.succ_le_of_lt (packBound t)⟩

theorem distinct {s t : Tape} (e : s.length = t.length) (h : label s = label t) :
    s = t := by
  have u : pack s = pack t := Nat.succ.inj h
  apply List.ext_getElem e
  intro i hs ht
  have a := bitOfPack (List.getElem?_eq_getElem hs)
  have b := bitOfPack (List.getElem?_eq_getElem ht)
  rw [u] at a
  exact a.symm.trans b

theorem occupies (n : Nat) {i : Nat} (hi : i < 2^n) :
    ∃ t : Tape, t.length = n ∧ pack t = i := by
  induction n generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    exact ⟨[],rfl,by rw [pack]; omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    obtain ⟨t,ht,he⟩ := ih (i:=i/2) (by omega)
    by_cases h : i%2 = 0
    · exact ⟨false :: t,by simp [ht],by rw [pack,he]; change 2*(i/2)+0=i; omega⟩
    · exact ⟨true :: t,by simp [ht],by rw [pack,he]; change 2*(i/2)+1=i; omega⟩

theorem noGaps {n j : Nat} (p : 0 < j) (q : j ≤ ReturnLaw.Transfer.places n) :
    ∃ t : Tape, t.length = n ∧ label t = j ∧
      ∀ v : Tape, v.length = n → label v = j → v = t := by
  obtain ⟨t,ht,h⟩ := occupies n (i:=j-1) (by unfold ReturnLaw.Transfer.places at q; omega)
  have a : label t = j := by unfold label; omega
  exact ⟨t,ht,a,fun _ e f => distinct (e.trans ht.symm) (f.trans a.symm)⟩

theorem zeroAt {t : Tape} {x y n : Nat} (he : t.length = n)
    (h : ∀ i ≤ ReturnLaw.Transfer.places n, x * 10^i / y = 0) :
    (x * 10^(label t) / y) % 10 = 0 := by
  rw [h _ (labelBound he).2]

end
end ReturnLaw.Transfer
