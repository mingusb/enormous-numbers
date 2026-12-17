import ColorVisit

namespace TreeColors
open Classical
noncomputable section
namespace Binary
open Ramsey

variable {n k m L d : Nat}

def compose (B : Basis k m) (A : Basis m L) : Basis k L where
  col := applyBits B.col m ∘ A.col
  pos := A.pos ∘ B.pos
  bound := fun i b => small _ B.bound _ (A.bound i b)
  fits := fun i b => A.fits _ (B.fits i b)
  pivot := fun i b => by
    simp only [Function.comp_apply,A.pivot _ (B.fits i b),
      single B.col (B.fits i b),B.pivot i b]
  early := fun i b j t => by
    have a := A.early (B.pos i) (B.fits i b) j t
    change applyBits B.col m (A.col j) < _
    rw [low _ a (Nat.le_of_lt (B.fits i b))]
    exact small _ (B.early i b) _ a

def columns (p : Dual.Partition) (m) : Basis m (p.cut (2^m)) where
  col := p.name
  pos := fun i => p.cut (2^i)
  bound := fun i => p.before i _
  fits := fun _ h => p.inc (up h)
  pivot := fun _ _ => p.hit _
  early := fun _ _ j => p.before j _

theorem geometric {C : Paint} (b : ∀ w, C w < d) (n k : Nat) :
    ∃ N, Found n k N C := by
  obtain ⟨p,c,g⟩ := Dual.infinite (2^k) C b
  let m := n + p.cut 1 + k
  refine ⟨p.cut (2^m)+1,m,p.cut (2^m),columns p m,Nat.lt_succ_self _,rfl,c,?_⟩
  intro B
  obtain ⟨q,u,e⟩ := rigid (complete B)
  have r : image B (columns p m) = (q.comp p).pre (2^k) := by
    change chunk _ (applyBits B.col m ∘ p.name) =
      chunk (p.cut (q.cut (2^k))) (q.name ∘ p.name)
    rw [u]
    apply KeySet.sameChunk
    exact fun i h => (e _ (p.before i _ h)).symm
  rw [r,g]

def display (X : Nat → Paint) : Paint := fun w => X w.length w
def Prefix (n k d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < d) ∧ X i = clip (Alphabet.menu (2^k) i) C) ∧
    ¬Found n k N (display X)

theorem menus (n k d) : Menus (Prefix n k d) := by
  constructor
  · intro i m x y le e z
    constructor
    · intro j h
      rw [← e _ h]
      exact z.1 j (by omega)
    rintro ⟨r,l,A,g,h,c,s⟩
    apply z.2
    refine ⟨r,l,A,Nat.lt_of_lt_of_le g le,h,c,?_⟩
    intro B
    have a : (image B A).length < i := by rw [image,lengthChunk];exact g
    unfold display
    rw [e _ a]
    exact s B
  intro i
  obtain ⟨L,t⟩ := tables (Alphabet.menu (2^k) i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,b,e⟩ := p.1 i l
  rw [e];exact t C b

theorem exactRun (n k) (h : 0 < d) : Peak (Counter n k d) (run n k d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n k d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Prefix n k d m X := by
      obtain ⟨m,a,C,b,t⟩ := u j
      refine ⟨m,a,fun i => clip (Alphabet.menu (2^k) i) C,fun _ _ => ⟨C,b,rfl⟩,?_⟩
      rintro ⟨r,l,A,e,f,c,y⟩
      apply t
      refine ⟨r,l,A,e,f,c,?_⟩
      intro B
      have a := y B
      have good : Alphabet.Good (2^k) (image B A) := by
        intro i s
        obtain ⟨j,q,rfl⟩ := Alphabet.indexChunk s
        exact (compose B A).bound j q
      simp only [display,clip] at a
      rwa [ite_eq_left (Alphabet.has good (Nat.le_refl _))] at a
    obtain ⟨X,H⟩ := compactPlay (menus n k d) many
    have b (w) : display X w < d := by
      obtain ⟨C,t,e⟩ := (H (w.length+1)).1 w.length (Nat.lt_succ_self _)
      unfold display
      rw [e]
      unfold clip;split
      · exact t _
      exact h
    obtain ⟨N,s⟩ := geometric b n k
    exact (H N).2 s
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => h,fun ⟨_,_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

end Binary

end
end TreeColors
