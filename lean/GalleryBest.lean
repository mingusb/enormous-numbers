import GalleryFinite
import GalleryParade

namespace Galleries
open Classical
noncomputable section

universe u
variable {X : Type u} {L : List (Plot X)} {k n : Nat} {h : Nat → X} {p : Plot X}

theorem maskAt (L : List (Plot X)) (k : Nat) :
    ∃ A, art L k = mask A := by
  cases k with
  | zero => exact ⟨_,rfl⟩
  | succ _ => exact ⟨_,rfl⟩

theorem blank (L : List (Plot X)) (k : Nat) : art L k (fun _ _ => False) := by
  obtain ⟨A,e⟩ := maskAt L k
  rw [e,show (fun _ _ : X => False) = negative (fun _ _ => True) by funext a b;simp [negative]]
  exact .invert .full

theorem vacant (L : List (Plot X)) (h : Nat → X) (k : Nat) : possible L h k 0 :=
  ⟨_,fun _ => 0,blank L k,⟨fun e => False.elim e,0,fun _ e => False.elim e⟩,
    (fun _ _ _ b => False.elim (Nat.not_lt_zero _ b)),fun _ b => False.elim (Nat.not_lt_zero _ b)⟩

theorem common (l : List (Plot X)) (h : Nat → X) :
    ∃ b, ∀ p ∈ l, diagram (project h p) → ∀ f n, play (project h p) f n → n ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons r l ih =>
    obtain ⟨b,t⟩ := ih
    by_cases a : diagram (project h r)
    · obtain ⟨m,v⟩ := a.2
      refine ⟨b+(layout (project h r) m).length,?_⟩
      intro p u e f n z
      rcases List.mem_cons.mp u with rfl|g
      · exact Nat.le_trans (upper (seated v) z) (Nat.le_add_left _ _)
      exact Nat.le_trans (t _ g e _ _ z) (Nat.le_add_right _ _)
    refine ⟨b,?_⟩
    intro p u e
    rcases List.mem_cons.mp u with rfl|g
    · contradiction
    exact t _ g e

theorem optimum (L : List (Plot X)) (h : Nat → X) (k) :
    possible L h k (record L h k) ∧ ∀ m, possible L h k m → m ≤ record L h k := by
  obtain ⟨l,u⟩ := finite L k
  obtain ⟨b,v⟩ := common l h
  have w : ∀ m, possible L h k m → m ≤ b := by
    rintro m ⟨p,f,s,d,g⟩
    exact v _ (u _ s) d f m g
  have a := peak (vacant L h k) w
  rw [record,dite_eq_left a]
  exact choose_spec a

theorem earns (a : art L k p) (b : diagram (project h p))
    {l : List Cell} (s : lists (project h p) l) : l.length ≤ record L h k := by
  obtain ⟨f,g⟩ := (area b s).1
  exact (optimum L h k).2 _ ⟨_,_,a,b,g⟩

end
end Galleries
