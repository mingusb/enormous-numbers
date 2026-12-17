import DistancesPlay
import SpectrumTests

namespace Distances
open Classical
noncomputable section

variable {m h : Nat} {a b : Table} {i j u v : Nat}

abbrev relates (m : Nat) (a b : Table) (i j : Nat) :=
  shared m a b (Rooks.small.dot i) (Rooks.small.dot j)

theorem numbered (t : twin m (h+1) a b) (i : Nat) :
    ∃ j s, twin (m+1) h (extend a (origin i)) (extend b s) ∧
      relates (m+1) (extend a (origin i)) (extend b s) i j := by
  obtain ⟨s,d⟩ := t.more (origin i)
  exact ⟨s.index,s,d,shared.new natural⟩

theorem aligned (t : twin m h a b) (r : relates m a b i j) (s : relates m a b i v) :
    j = v := Rooks.inSmall.one (t.agree r s)

theorem preserved {p} (l : Spectrum.binary p) (t : twin m h a b)
    (z : Rooks.rounds < h) (r : relates m a b i j) (s : relates m a b u v) :
    p i u ↔ p j v := by
  obtain ⟨g,f,c⟩ := l
  rw [← c,← c]
  apply allGames Rooks.rounds f z t
  intro k d
  match k with
  | 0 => exact r
  | _+1 => exact s

theorem prices {g} (t : g ∈ Rooks.challenges) : Spectrum.binary g := by
  obtain ⟨w,b,rfl⟩ := List.mem_map.mp t
  exact ⟨w,b,fun i j => Iff.rfl⟩

theorem retains {g} (l : Spectrum.binary g)
    (t : twin m (h+2) a b) (z : Rooks.rounds < h)
    (r : relates m a b i j) (s : relates m a b u v) :
    Rooks.frontier g i u → Rooks.frontier g j v := by
  rintro ⟨w,d⟩
  refine ⟨(preserved l t (by omega) r s).mp w,?_⟩
  intro x y p q a'
  obtain ⟨x',_,f,c⟩ := numbered t.rev x
  obtain ⟨y',_,k,e⟩ := numbered f y
  have b₁ := (preserved Spectrum.orderGame k z c.more r.rev.more.more).mp p
  have b₂ := (preserved Spectrum.orderGame k z e s.rev.more.more).mp q
  have b₃ := (preserved l k z c.more e).mp a'
  obtain ⟨rfl,rfl⟩ := d x' y' b₁ b₂ b₃
  exact ⟨aligned k.rev c.rev.more r.more.more,aligned k.rev e.rev s.more.more⟩

theorem atSite {i j} (v : pattern i j) (l : Rooks.rounds+4 < layers)
    {g} (u : g ∈ Rooks.challenges) {x y} (w : Rooks.frontier g x y)
    (s : i ≤ Spectrum.ceiling (x+1)) :
    ∃ a b, Rooks.frontier g a b ∧ j ≤ Spectrum.ceiling (a+1) := by
  have f : ∀ n, Rooks.rounds+4 < n →
      twin 1 n (fun _ => origin i) (fun _ => origin j) →
      ∃ a b, Rooks.frontier g a b ∧ j ≤ Spectrum.ceiling (a+1) := by
    intro n e t
    obtain ⟨h,rfl⟩ : ∃ h, n = h+4 := ⟨n-4,by omega⟩
    obtain ⟨a,_,p,r⟩ := numbered t x
    obtain ⟨b,_,q,d⟩ := numbered p y
    have c : relates 1 (fun _ => origin i) (fun _ => origin j) i j :=
      ⟨0,by decide,_,natural,rfl,rfl⟩
    exact ⟨a,b,retains (prices u) q (by omega) r.more d w,
      (preserved Spectrum.ceilingGame q (by omega) c.more.more r.more).mp s⟩
  exact f _ l v

end
end Distances
