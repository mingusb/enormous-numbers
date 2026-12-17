import ColorGrove

/-! A partition of the natural numbers with infinitely many blocks,
numbered in order of first occurrence. -/
namespace TreeColors
open Classical
noncomputable section
namespace Dual
open Alphabet Ramsey

structure Partition where
  name : Rate
  cut : Rate
  hit : ∀ i, name (cut i) = i
  before : ∀ i j, i < cut j → name i < j

namespace Partition
variable {p q : Partition}

theorem inc (p : Partition) : Increases p.cut := by
  intro i j h
  apply Nat.lt_of_not_ge
  intro r
  rcases Nat.eq_or_lt_of_le r with e|e
  · exact Nat.ne_of_lt h (by rw [← p.hit i,← e,p.hit])
  have g := p.before (p.cut j) i e
  rw [p.hit] at g
  omega

theorem first (p : Partition) : p.cut 0 = 0 :=
  Nat.eq_zero_of_not_pos (fun h => Nat.not_lt_zero _ (p.before 0 0 h))

theorem slow (p : Partition) (i) : i ≤ p.cut i := by
  have := Front.order p.inc i
  omega

theorem early (p : Partition) (i) : p.name i ≤ i :=
  Nat.le_of_lt_succ (p.before i (i+1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (p.slow _)))

def trivial : Partition := ⟨id,id,fun _ => rfl,fun _ _ h => h⟩
def comp (q p : Partition) : Partition where
  name := q.name ∘ p.name
  cut := p.cut ∘ q.cut
  hit := fun i => by simp [p.hit,q.hit]
  before := fun i j h => q.before _ _ (p.before _ _ h)

theorem assoc (r q p : Partition) : (r.comp q).comp p = r.comp (q.comp p) := rfl

def pre (p : Partition) (k : Nat) : Word := chunk (p.cut k) p.name

theorem len (p : Partition) (k) : (p.pre k).length = p.cut k := lengthChunk ..

theorem atPre (p : Partition) {i k} (e : i < p.cut k) :
    (p.pre k).getD i 0 = p.name i := KeySet.atIndex _ e

theorem colors (p : Partition) (k) : Good k (p.pre k) := by
  intro i h
  obtain ⟨j,b,rfl⟩ := Alphabet.indexChunk h
  exact p.before j k b

theorem cutEq {k} (e : p.pre k = q.pre k) : p.cut k = q.cut k := by
  rw [← p.len,e,q.len]

theorem agree {k} (e : p.pre k = q.pre k) :
    Agree (p.cut k) p.name q.name := by
  intro i b
  rw [← p.atPre b,e,q.atPre ((cutEq e) ▸ b)]

def expand (p : Partition) (w : Word) : Word :=
  (p.pre w.length).map (fun i => w.getD i 0)

theorem merge (p q : Partition) (k : Nat) :
    p.expand (q.pre k) = (q.comp p).pre k := by
  rw [expand,q.len]
  change (chunk (p.cut (q.cut k)) p.name).map _ = chunk _ _
  rw [mapChunk]
  apply KeySet.sameChunk
  intro i h
  exact q.atPre (p.before _ _ h)

def Fixed (p : Partition) (d : Nat) := ∀ i, i < d → p.cut i = i

theorem fixedName {d} (e : p.Fixed d) (i) (h : i < d) : p.name i = i := by
  have s := p.hit i
  rwa [e _ h] at s

theorem keep {d k} (e : p.Fixed d) (a : q.cut k < d) :
    (q.comp p).pre k = q.pre k := by
  change chunk (p.cut (q.cut k)) (q.name ∘ p.name) = chunk _ _
  rw [e _ a]
  apply KeySet.sameChunk
  exact fun i h => congrArg q.name (fixedName e i (by omega))

end Partition

end Dual

end
end TreeColors
