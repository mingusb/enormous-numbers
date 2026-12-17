import HarmonicsTrace

/-! Translate a table of dependent tuples into a table on just
one alphabet. The tags are lists of natural numbers. -/
namespace FlatTables
open Classical Census Harmonics
noncomputable section

abbrev Tag := List Nat
abbrev Letter := Tag × Point.{2}
abbrev Row := List Letter
abbrev Field := Type 2 → Tape → Row → Prop

def many (a : Tag) := 7 :: a
def hom (a b : Tag) := 8 :: a.length :: (a ++ b)

def tag : Axis → Tag
  | .point => [0]
  | .number => [1]
  | .truth => [2]
  | .family => [3]
  | .element => [4]
  | .classOf => [5]
  | .member => [6]
  | .series a => many (tag a)
  | .arrow a b => hom (tag a) (tag b)

theorem homInj {a b c d} (h : hom a b = hom c d) : a = c ∧ b = d := by
  obtain ⟨e,q⟩ := (List.cons.inj (List.cons.inj h).2)
  have u := congrArg (List.take a.length) q
  have v := congrArg (List.drop a.length) q
  have l : a = c := by simpa only [List.take_left,e,List.take_left'] using u
  subst c
  exact ⟨rfl,List.append_cancel_left q⟩

theorem tagInj {a b} (h : tag a = tag b) : a = b := by
  induction a generalizing b <;> cases b <;> simp [tag,many,hom] at h <;> try rfl
  · rename_i i j u v k l
    obtain ⟨p,q⟩ := homInj (a:=tag i) (b:=tag j) (c:=tag k) (d:=tag l)
      (by simp [hom,h.1,h.2])
    rw [u p,v q]
  · rename_i i u j
    rw [u h]

def letter {M} (v : Coord M) : Letter := (tag v.1,embedTwo v.2)
def line {M} (l : List (Coord M)) : Row := l.map letter

theorem letterInj {M} {x y : Coord M} (h : letter x = letter y) : x = y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨a,b⟩ := Prod.mk.inj h
  have t : i = j := tagInj a
  subst j
  have : x = y := eq_of_heq (Sigma.mk.inj b).2
  rw [this]

theorem lineInj {M} {s t : List (Coord M)} (h : line s = line t) : s = t := by
  induction s generalizing t <;> cases t
  · rfl
  · contradiction
  · contradiction
  · rename_i x s ih y t
    have u := List.cons.inj h
    rw [letterInj u.1,ih u.2]

end
end FlatTables
