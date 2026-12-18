import DovetailDigits

namespace Dovetail

def sectionJobs (n q : Nat) :=
  (tables q).flatMap fun m => (words bits (n-q)).map fun w => Job.mk m w

theorem sectionLength (n q : Nat) : (sectionJobs n q).length = jobs n q := by
  rw [sectionJobs,flats (n:=2^(n-q)) (xs:=tables q)
    (g:=fun m => (words bits (n-q)).map fun w => Job.mk m w)
    (fun _ => (List.length_map _).trans (wordsLen bits (n-q))),tableCount]
  rfl

theorem sectionStart (n q : Nat) :
    ((List.range q).flatMap (sectionJobs n)).length = before n q := by
  rw [List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun j _ => sectionLength n j)

theorem atSection {n q i : Nat} {p} (l : q ≤ n)
    (h : (sectionJobs n q)[i]? = some p) :
    (batch n)[before n q+i]? = some p := by
  have split : ∃ rest, List.range (n+1) = List.range q ++ [q] ++ rest := by
    let rest := (List.range (n-q)).map fun j => q+1+j
    refine ⟨rest,?_⟩
    rw [← List.range_succ,← List.range_add,Nat.add_comm (q+1)]
    congr 1
    omega
  obtain ⟨r,e⟩ := split
  change ((List.range (n+1)).flatMap (sectionJobs n))[_]? = some p
  rw [e,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,← sectionStart]
  exact inLeft (inRight h)

theorem location {p : Job} (v : p.valid) : locate p = address p := by
  apply Eq.symm
  apply (List.Nodup.getElem?_inj (seat v (Nat.lt_succ_self _)) (unique _)).mp
  rw [← fixedIndex v (Nat.lt_succ_self _),slotAt (memRoster.mpr ⟨v,Nat.lt_succ_self _⟩)]
  symm
  rw [roster]
  dsimp only [locate]
  rw [← admittedCount]
  apply inRight
  apply atSection (Nat.le_add_right _ _)
  unfold sectionJobs
  rw [Nat.add_sub_cancel_left]
  refine inBlock (fun m => (List.length_map _).trans (wordsLen bits _))
    (findWord (s:=p.code) (fun a h => memPairs.mpr
      ⟨memAct.mpr (v a h).1,memAct.mpr (v a h).2⟩)) ?_
  rw [List.getElem?_map,findWord (s:=p.input) (fun a _ => bitIn a)]
  rfl

end Dovetail
