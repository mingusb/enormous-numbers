import TreeGlue

/-! The minimal bad sequence proof for finite trees. Subtrees of a minimal bad
sequence form a well-quasi-ordered set. Higman's lemma applies to arbitrary
enumerations of the branches, and glue combines the resulting embeddings. -/
namespace TreeExistence
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open Set Set.PartiallyWellOrderedOn
namespace T
instance (t : T) : Finite t.Branch :=
  Finite.of_injective (fun x : t.Branch => (⟨x.val,x.property.1⟩ : ↥t.v))
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥t.v => z.val) h)
instance (t : T) : Fintype t.Branch := Fintype.ofFinite _
def pieces (t : T) : List T := (Finset.univ : Finset t.Branch).toList.map piece
theorem memPieces {t u : T} : u ∈ t.pieces ↔ ∃ b : t.Branch, piece b = u := by
  simp [pieces]
theorem separate (t : T) : t.pieces.Nodup :=
  List.Nodup.map (piece_inj t) (Finset.nodup_toList _)

theorem selection {l r : List T} (a : List.SublistForall₂ Emb l r) (hr : r.Nodup) :
    ∃ g : T → T, (∀ x ∈ l, g x ∈ r ∧ Emb x (g x)) ∧
      ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y := by
  induction a with
  | nil => exact ⟨id,by simp⟩
  | @cons_right b l r _ ih =>
    obtain ⟨g,h,k⟩ := ih (List.nodup_cons.mp hr).2
    exact ⟨g,fun x hx => ⟨List.mem_cons_of_mem _ (h x hx).1,(h x hx).2⟩,k⟩
  | @cons a b l r ab _ ih =>
    obtain ⟨notin,nod⟩ := List.nodup_cons.mp hr
    obtain ⟨g,h,k⟩ := ih nod
    refine ⟨fun x => if x = a then b else g x,?_,?_⟩
    · intro x hx
      dsimp only
      by_cases e : x = a
      · subst x; simpa using ab
      rw [ite_eq_right e]
      have r := h x ((List.mem_cons.mp hx).resolve_left e)
      exact ⟨List.mem_cons_of_mem _ r.1,r.2⟩
    · intro x hx y hy hh
      dsimp only at hh
      by_cases e : x = a
      · subst x
        by_cases u : y = a
        · exact u.symm
        rw [ite_eq_left rfl,ite_eq_right u] at hh
        exact (notin (hh.symm ▸ (h y ((List.mem_cons.mp hy).resolve_left u)).1)).elim
      have mx := (List.mem_cons.mp hx).resolve_left e
      by_cases u : y = a
      · subst y
        rw [ite_eq_right e,ite_eq_left rfl] at hh
        exact (notin (hh ▸ (h x mx).1)).elim
      rw [ite_eq_right e,ite_eq_right u] at hh
      exact k x mx y ((List.mem_cons.mp hy).resolve_left u) hh

theorem assembled {t s : T} (color : t.col t.rt = s.col s.rt)
    (a : List.SublistForall₂ Emb t.pieces s.pieces) : Emb t s := by
  obtain ⟨f,h,inj⟩ := selection a (separate s)
  have orig (i : t.Branch) : piece i ∈ t.pieces := memPieces.mpr ⟨i,rfl⟩
  have image (i : t.Branch) := memPieces.mp (h _ (orig i)).1
  choose g matchG using image
  apply glue color.symm g
  · intro i j e
    apply piece_inj t
    apply inj _ (orig i) _ (orig j)
    rw [← matchG i,← matchG j,e]
  · intro i
    rw [matchG i]
    exact (h _ (orig i)).2

def rank (t : T) := t.v.card
def branches (f : ℕ → T) : Set T := {u | ∃ n, u ∈ (f n).pieces}

theorem below {f : ℕ → T} (bad : IsBadSeq Emb Set.univ f)
    (min : ∀ n, IsMinBadSeq Emb rank Set.univ n f) :
    (branches f).PartiallyWellOrderedOn Emb := by
  rw [iff_forall_not_isBadSeq]
  intro g hg
  have seed : ∃ n, ∃ i, g i ∈ (f n).pieces := by
    obtain ⟨n,h⟩ := hg.1 0
    exact ⟨n,0,h⟩
  let j := Nat.find seed
  obtain ⟨k,hk⟩ := Nat.find_spec seed
  change g k ∈ (f j).pieces at hk
  let a := fun n => if n < j then f n else g (n-j+k)
  apply min j a (fun _ h => (ite_eq_left h).symm)
  · simp only [a,ite_eq_right (lt_irrefl j),Nat.sub_self,Nat.zero_add]
    obtain ⟨b,hb⟩ := memPieces.mp hk
    rw [← hb]
    exact subSmaller b.property
  refine ⟨fun _ => Set.mem_univ _,?_⟩
  intro m n lt e
  dsimp [a] at e
  by_cases u : n < j
  · rw [ite_eq_left u,ite_eq_left (lt_trans lt u)] at e
    exact bad.2 m n lt e
  rw [ite_eq_right u] at e
  by_cases v : m < j
  · rw [ite_eq_left v] at e
    obtain ⟨p,hp⟩ := hg.1 (n-j+k)
    have jp : j ≤ p := Nat.find_min' seed ⟨_,hp⟩
    obtain ⟨b,hb⟩ := memPieces.mp hp
    rw [← hb] at e
    exact bad.2 m p (lt_of_lt_of_le v jp) (TreeExistence.chain e (embedsSub b.property.1))
  rw [ite_eq_right v] at e
  exact hg.2 _ _ (by omega) e

theorem kruskal : WellQuasiOrdered Emb := by
  rw [← Set.partiallyWellOrderedOn_univ_iff,iff_not_exists_isMinBadSeq rank]
  rintro ⟨f,bad,min⟩
  have hp := partiallyWellOrderedOn_sublistForall₂ Emb (below bad min)
  have colors : (Set.univ : Set Color).PartiallyWellOrderedOn Eq :=
    Set.partiallyWellOrderedOn_univ_iff.mpr (Finite.wellQuasiOrdered Eq)
  obtain ⟨i,j,lt,col,sub⟩ := (colors.prod hp).exists_lt
    (f:=fun n => ((f n).col (f n).rt,(f n).pieces))
    (fun n => ⟨Set.mem_univ _,fun _ h => ⟨n,h⟩⟩)
  exact bad.2 i j lt (assembled col sub)

#print axioms kruskal
end T

end
end TreeExistence
