import ParityMatrix

/-! Binary elimination. Add a fixed pivot row to any chosen rows.
With the right choice one rectangle then vanishes identically. -/

namespace Parity
open Classical
noncomputable section

def change (k : Strip) (u : Row) (a : Tile) : Tile :=
  (fun x => a.1 x ^^ (k x && a.1 u),a.2)

theorem combine (a b c d e : Bool) :
    (((a ^^ (b && c)) && d) ^^ e) = (((a && d) ^^ (b && (c && d))) ^^ e) := by
  rw [Bool.and_xor_distrib_right,Bool.and_assoc]

theorem mixRow (k : Strip) (u : Row) (l : List Tile) (x y : Row) :
    paint x y (l.map (change k u)) = (paint x y l ^^ (k x && paint u y l)) := by
  induction l with
  | nil => simp [paint]
  | cons a l ih =>
    rw [List.map_cons,paint,ih,paint,paint,change,combine,Bool.and_xor_distrib_left]
    simp only [Bool.xor_assoc]
    rw [← Bool.xor_assoc (k x && _),Bool.xor_comm (k x && _),Bool.xor_assoc]

theorem pivot {l : List Tile} {u v : Row} (h : paint u v l = true) :
    ∃ k : Strip, ∃ w : List Tile, w.length + 1 = l.length ∧
      ∀ x y, paint x y w = (paint x y l ^^ (k x && paint u y l)) := by
  induction l with
  | nil => simp [paint] at h
  | cons a l ih =>
    cases c : a.1 u with
    | false =>
      have q : paint u v l = true := by simpa [paint,c] using h
      obtain ⟨k,w,g,f⟩ := ih q
      refine ⟨k,a::w,by simp [g],?_⟩
      intro x y
      simp only [paint,c,f,Bool.false_and,Bool.false_xor,Bool.xor_assoc]
    | true =>
      refine ⟨a.1,l.map (change a.1 u),by simp,?_⟩
      intro x y
      rw [← mixRow]
      simp only [List.map_cons,paint,change,c,Bool.and_true,Bool.xor_self,Bool.false_and,
        Bool.false_xor]

abbrev Pair := Row × Row

def stairs (s : List Pair) (l : List Tile) :=
  (∀ a ∈ s, paint a.1 a.2 l = true) ∧
  s.Pairwise (fun a b => paint a.1 b.2 l = false)

theorem independent {s l} (h : stairs s l) : s.length ≤ l.length := by
  induction s generalizing l with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨k,w,b,d⟩ := pivot (h.1 a List.mem_cons_self)
    have off (t) (v : t ∈ s) (x) : paint x t.2 w = paint x t.2 l := by
      rw [d,(List.pairwise_cons.mp h.2).1 t v]
      simp
    have z : stairs s w := by
      constructor
      · intro t v
        rw [off _ v]
        exact h.1 _ (List.mem_cons_of_mem _ v)
      exact (List.pairwise_cons.mp h.2).2.imp_of_mem
        fun _ v u => (off _ v _).trans u
    rw [List.length_cons,← b]
    exact Nat.succ_le_succ (ih z)

end
end Parity
