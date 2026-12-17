import ColorRelabel

namespace TreeColors
open Classical
noncomputable section
namespace Relabel
open Vectors Ideals
variable {d : Nat} {G H : Sheet → Prop} {p q : Poly d}

theorem carry (h : ∀ p, G p → H p) (t : Made G p) : Made H p := by
  induction t with
  | nil => exact .nil
  | gen a => exact .gen (h _ a)
  | add _ _ a b => exact .add a b
  | mul v _ a => exact .mul v a
  | move v _ a => exact .move v a

theorem restore (a : Made G (Ideals.add p q)) (b : Made G q) : Made G p := by
  have e : Ideals.add (Ideals.add p q) q = p := by
    funext x;unfold Ideals.add;cases p x <;> cases q x <;> rfl
  exact e ▸ Made.add a b

theorem supportBound (h : ∀ p, G p → Bounded p.2) (a : Made G p) : Bounded p := by
  induction a with
  | nil => exact ⟨0,fun _ e => by contradiction⟩
  | gen t => exact h _ t
  | @add _ p q _ _ a b =>
    exact finiteSpan (G:=Bounded) (fun _ => id) (.sum (.gen a) (.gen b))
  | mul v _ b => exact finiteSpan (G:=Bounded) (fun _ => id) (.mul v (.gen b))
  | @move _ _ _ f _ _ b =>
    obtain ⟨t,l⟩ := b
    refine ⟨t,?_⟩
    intro x e
    obtain ⟨y,m,rfl⟩ := of_decide_eq_true e
    intro i
    unfold send
    split
    · exact l y m _
    exact Nat.zero_le _

theorem lead {p : Poly d} (a : Bounded p) (b : ¬Made G p) : ∃ x, Lead p x := by
  apply Ideals.leading (G:=fun _ => False) a
  intro s
  apply b
  clear b a
  induction s with
  | nil => exact .nil
  | gen h => exact False.elim h
  | sum _ _ x y => exact .add x y
  | mul v _ x => exact .mul v x

def Fresh (s : Nat → Sheet) (i : Nat) (x : Vec (s i).1) :=
  ∃ p, Made (Old s (i+1)) p ∧ ¬Made (Old s i) p ∧ Lead p x

theorem separate {s : Nat → Sheet} {i j} (b : ∀ k, Bounded (s k).2) (l : i < j)
    {x y} (a : Fresh s i x) (v : Fresh s j y)
    (m : ∀ z, Before z y → ¬Fresh s j z)
    (t : Words.Fits (List.ofFn x) (List.ofFn y)) : False := by
  obtain ⟨p,g,_,w⟩ := a
  obtain ⟨q,h,u,r⟩ := v
  obtain ⟨f,e,k⟩ := stretch _ _ t
  let z := send f x
  have jg : Made (Old s j) p := carry (fun _ ⟨t,g,b⟩ => ⟨t,by omega,b⟩) g
  let R := shift (gap y z) (rename f p)
  have M : Made (Old s j) R := .mul _ (.move e.one jg)
  have L : Lead R y := by
    have D : plus (gap y z) z = y := funext (fun i => Nat.sub_add_cancel (k i))
    have c : Lead R (plus (gap y z) z) := shifted (mainTerm w e)
    rwa [D] at c
  have m' : Made (Old s (j+1)) R := carry (fun _ ⟨t,g,b⟩ => ⟨t,by omega,b⟩) M
  have B := Made.add h m'
  have n : ¬Made (Old s j) (Ideals.add q R) := fun z => u (restore z M)
  obtain ⟨x,t⟩ := lead (supportBound (fun _ ⟨d,_,w⟩ => w ▸ b d) B) n
  exact m _ (cancel r L t) ⟨_,B,n,t⟩

theorem stops (s : Nat → Sheet) (b : ∀ k, Bounded (s k).2) :
    ∃ i, Made (Old s i) (s i).2 := by
  apply Classical.byContradiction
  intro g
  have new (i) : ∃ x, Fresh s i x := by
    have h : ¬Made (Old s i) (s i).2 := fun m => g ⟨i,m⟩
    obtain ⟨x,t⟩ := lead (b i) h
    exact ⟨x,_,.gen ⟨i,Nat.lt_succ_self _,rfl⟩,h,t⟩
  obtain ⟨w,p⟩ := Classical.axiomOfChoice (fun i => least _ (new i))
  obtain ⟨i,j,l,e⟩ := Embeds.higman naturalOrder (fun i => List.ofFn (w i))
  exact separate b l (p i).1 (p j).1 (p j).2 e

theorem finiteBasis (A : Sheet → Prop) (g : ∀ p, A p → Bounded p.2) :
    ∃ L : List Sheet, (∀ p ∈ L, A p) ∧ ∀ p : Sheet, A p → Made (fun s => s ∈ L) p.2 := by
  apply Classical.byContradiction
  intro u
  let B := {l : List Sheet // ∀ p ∈ l, A p}
  have step (l : B) : ∃ p : Sheet, A p ∧ ¬Made (fun q => q ∈ l.val) p.2 := by
    apply Classical.byContradiction
    exact fun h => u ⟨l.val,l.property,fun _ b => Classical.byContradiction (fun z => h ⟨_,b,z⟩)⟩
  let pick := fun l => choose (step l)
  let more := fun l : B => (⟨pick l :: l.val,List.forall_mem_cons.mpr
    ⟨(choose_spec (step l)).1,l.property⟩⟩ : B)
  let state : Nat → B := Nat.rec ⟨[],by simp⟩ (fun _ => more)
  let s := fun i => pick (state i)
  have before {i j} (t : j < i) : s j ∈ (state i).val := by
    induction t with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  obtain ⟨i,t⟩ := stops s (fun j => g _ (choose_spec (step (state j))).1)
  exact (choose_spec (step (state i))).2 (carry (by rintro _ ⟨j,l,rfl⟩;exact before l) t)

end Relabel

end
end TreeColors
