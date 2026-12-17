import LocksTranslation
import SpectrumTests

namespace Locks
open Classical
noncomputable section

open Rooks (Card Game)
variable {I : Type 5} {e : I → Object} {t : I → Rooks.Table} {n j m : Nat}

def names (e : I → Object) (j : Nat) (t : I → Rooks.Table) (n : Nat) :=
  ∀ i, i < j → computes e (fun a => key (t a i)) n

theorem names.more (q : names e j t n) :
    names (attach e key) (j+1) (fun v => Rooks.push v.2 (t v.1)) (n+1) := by
  intro i h
  cases i with
  | zero => exact (current e key).raise (Nat.zero_le _)
  | succ i => exact (q i (Nat.lt_of_succ_lt_succ h)).shift key

theorem games {g : Game} (s : g ∈ Rooks.stock j m) (q : names e j t n) :
    answers e (fun a => Rooks.win g (t a)) (n + 24 + 8*m) := by
  induction m generalizing I e j n g t with
  | zero =>
    simp only [Rooks.stock,Rooks.openings,List.mem_flatMap,List.mem_map,List.mem_range] at s
    obtain ⟨c,w,i,x,j,y,k,z,rfl⟩ := s
    exact interpret w (q _ x) (q _ y) (q _ z)
  | succ m ih =>
    rw [Rooks.stock] at s
    rcases List.mem_append.mp s with a|a
    · rcases List.mem_append.mp a with h|h
      · exact (ih h q).raise (by omega)
      obtain ⟨l,b,h⟩ := List.mem_flatMap.mp h
      obtain ⟨r,d,rfl⟩ := List.mem_map.mp h
      exact (((ih b q).not.or (ih d q).not).raise (by omega))
    obtain ⟨f,b,rfl⟩ := List.mem_map.mp a
    exact (domain.some (P:=fun i x => ¬Rooks.win f (Rooks.push x (t i)))
      cardDomain (ih b q.more).not).raise (by omega)

theorem readBinary {p} (h : Spectrum.binary p) {a b : I → Nat}
    (l : computes e (fun i => natural (a i)) n) (r : computes e (fun i => natural (b i)) n) :
    answers e (fun i => p (a i) (b i)) (n + 24 + 8*Rooks.rounds) := by
  obtain ⟨g,d,t⟩ := h
  have u : names e 2 (fun i => Rooks.start (a i) (b i)) n := by
    intro k _
    cases k with
    | zero => exact l
    | succ _ => exact r
  exact (games d u).change fun _ => t _ _

end
end Locks
