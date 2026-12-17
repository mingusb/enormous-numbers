import ColorFlip

namespace TreeColors
open Classical
noncomputable section
namespace Pairs
variable {A : Type} {G : Group A} {d : Nat}

def square (l : List A) := l.flatMap fun a => l.map (Prod.mk a)

theorem volume (l : List A) : (square l).length = l.length*l.length := by
  have u (r : List A) :
      (r.flatMap fun a => l.map (Prod.mk a)).length = r.length*l.length := by
    induction r with
    | nil => simp
    | cons a r ih => simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_cons,ih,Nat.succ_mul,Nat.add_comm]
  exact u _

theorem complete {l : List A} (h : lists l) : lists (square l) := by
  have u (r : List A) (a : r.Nodup) : (r.flatMap fun i => l.map (Prod.mk i)).Nodup := by
    induction r with
    | nil => exact .nil
    | cons x r ih =>
      obtain ⟨p,g⟩ := List.nodup_cons.mp a
      refine List.nodup_append.mpr ⟨Abelian.uniqueMap _ _ (fun _ _ e => congrArg Prod.snd e)
        h.1,ih g,?_⟩
      intro v b w c e
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      obtain ⟨i,z,y⟩ := List.mem_flatMap.mp c
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp y
      exact p ((Prod.mk.inj e).1.symm ▸ z)
  exact ⟨u _ h.1,fun v => List.mem_flatMap.mpr
    ⟨_,h.2 v.1,List.mem_map.mpr ⟨_,h.2 v.2,rfl⟩⟩⟩

theorem restrictList {l : List A} (h : lists l) (p : A → Prop) :
    ∃ r : List {x // p x}, lists r := by
  let q := l.filter (fun a => decide (p a))
  have w (a) : a ∈ q ↔ p a := by simp [q,h.2]
  let u := fun a => (w a).mp
  let r := q.attachWith p u
  have v : (r.map Subtype.val).Nodup := by
    have e : r.map Subtype.val = q := by simp [r]
    rw [e]
    exact h.1.sublist (List.filter_sublist)
  refine ⟨r,?_,fun x => (List.mem_attachWith u x).mpr ((w _).mpr x.property)⟩
  exact (List.pairwise_map.mp v).imp (fun a e => a (congrArg Subtype.val e))

theorem factor {l : List A} (h : lists l) (p : Link G) :
    ∃ r : List p.Fix, lists r ∧ l.length = r.length*r.length := by
  obtain ⟨r,u⟩ := restrictList h (fun x => p.z.act x = x)
  have w := complete u
  have d := Abelian.uniqueMap _ _ p.inject w.1
  have a := d.length_le_of_subset (l₂:=l) (fun _ _ => h.2 _)
  have b : l ⊆ (square r).map p.combine := by
    intro x _
    obtain ⟨v,rfl⟩ := p.onto x
    exact List.mem_map.mpr ⟨v,w.2 _,rfl⟩
  have c := Nat.le_antisymm (h.1.length_le_of_subset b) a
  exact ⟨_,u,by simpa [volume] using c⟩

theorem floor {l : List A} (h : lists l) (g : Group A) : 3 ≤ l.length := by
  obtain ⟨a,e⟩ := g.live
  have u : g.neg a ≠ g.zero := by
    intro v
    have w := g.cancel a
    rw [v,g.unit] at w
    exact e w
  have w : g.neg a ≠ a := fun q => e (noFixed q)
  have v : [g.neg a,a,g.zero].Nodup := by simp [e,u,w]
  exact v.length_le_of_subset (fun _ _ => h.2 _)

theorem forced {m} (h : possible d m) : ∃ q : Nat, 3 ≤ q ∧ m = q^(2^d) := by
  induction d generalizing m with
  | zero =>
    obtain ⟨A,G,_,l,t,rfl⟩ := h
    exact ⟨_,floor t G,by simp⟩
  | succ d ih =>
    obtain ⟨A,G,S,l,t,rfl⟩ := h
    obtain ⟨r,u,w⟩ := factor t (pair S)
    obtain ⟨q,a,b⟩ := ih (m:=r.length) ⟨_,_,remaining S,r,u,rfl⟩
    exact ⟨q,a,by rw [w,b,Nat.pow_succ,Nat.pow_mul,Nat.pow_two]⟩

def double (G : Group A) : Group (A × A) where
  zero := (G.zero,G.zero)
  plus a b := (G.plus a.1 b.1,G.plus a.2 b.2)
  neg a := (G.neg a.1,G.neg a.2)
  unit a := Prod.ext (G.unit _) (G.unit _)
  cancel a := Prod.ext (G.cancel _) (G.cancel _)
  comm a b := Prod.ext (G.comm ..) (G.comm ..)
  assoc a b c := Prod.ext (G.assoc ..) (G.assoc ..)
  twice a b e := Prod.ext (G.twice _ _ (Prod.mk.inj e).1) (G.twice _ _ (Prod.mk.inj e).2)
  halves a := by
    obtain ⟨x,u⟩ := G.halves a.1
    obtain ⟨y,v⟩ := G.halves a.2
    exact ⟨(x,y),Prod.ext u v⟩
  live := by
    obtain ⟨x,h⟩ := G.live
    exact ⟨(x,x),fun e => h (Prod.mk.inj e).1⟩

def swap (G : Group A) : Flip (double G) :=
  ⟨fun a => (a.2,a.1),fun _ => rfl,fun _ _ => rfl⟩

def sign (G : Group A) : Flip (double G) :=
  ⟨fun a => (a.1,G.neg a.2),fun _ => Prod.ext rfl (inverse G _),
    fun _ _ => Prod.ext rfl (distributes G ..)⟩

def lift (F : Flip G) : Flip (double G) :=
  ⟨fun a => (F.act a.1,F.act a.2),fun _ => Prod.ext (F.invol _) (F.invol _),
    fun _ _ => Prod.ext (F.linear ..) (F.linear ..)⟩

theorem together {f g : Flip G} (h : commute f g) : commute (lift f) (lift g) :=
  fun a => Prod.ext (h a.1) (h a.2)

def grow (S : System G d) : System (double G) (d+1) where
  x := Fin.cases (swap G) (fun i => lift (S.x i))
  z := Fin.cases (sign G) (fun i => lift (S.z i))
  cross i a := by
    induction i using Fin.cases with
    | zero => exact Prod.ext (inverse G a.2).symm rfl
    | succ i => exact Prod.ext (S.cross i a.1) (S.cross i a.2)
  xx i j := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => rfl
    · exact fun _ => rfl
    · exact fun _ => rfl
    exact together (S.xx _ _)
  zz i j := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => rfl
    · exact fun _ => Prod.ext rfl (negates _ _).symm
    · exact fun _ => Prod.ext rfl (negates _ _)
    exact together (S.zz _ _)
  zx i j h := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact False.elim (h rfl)
    · exact fun _ => Prod.ext rfl (negates _ _).symm
    · exact fun _ => rfl
    exact together (S.zx _ _ (by simpa using h))

def trit : Group (Fin 3) where
  zero := 0
  plus a b := a+b
  neg a := -a
  unit := by decide
  cancel := by decide
  comm := by decide
  assoc := by decide
  twice := by decide
  halves := by decide
  live := by decide

def base : System trit 0 where
  x := Fin.elim0
  z := Fin.elim0
  cross i := Fin.elim0 i
  xx i := Fin.elim0 i
  zz i := Fin.elim0 i
  zx i := Fin.elim0 i

theorem construct (d) : possible d (3^(2^d)) := by
  induction d with
  | zero => exact ⟨_,_,base,[0,1,2],⟨by decide,by decide⟩,rfl⟩
  | succ d ih =>
    obtain ⟨A,G,S,l,t,b⟩ := ih
    exact ⟨_,_,grow S,square l,complete t,by rw [volume,b,Nat.pow_succ,Nat.pow_mul,Nat.pow_two]⟩

theorem sharp (d) : least d = 3^(2^d) := by
  obtain ⟨a,b⟩ := minimumSpec (P:=possible d) ⟨_,construct d⟩
  obtain ⟨q,h,e⟩ := forced a
  exact Nat.le_antisymm (b _ (construct d)) (Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.le_of_eq e.symm))

theorem far (d) : d < least d := by
  rw [sharp]
  exact Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide) _))
end Pairs

theorem sixtyFifthLarge : 256 ≤ sixtyFifthEntry :=
  Nat.le_trans sixtyFourthLarge (Nat.le_of_lt sixtyFifthWins)

namespace PlotScale
theorem sixtySixthJump :
    repeatOp unit (Signals.depth sixtyFifthEntry) sixtyFifthEntry < sixtySixthEntry :=
  Nat.lt_trans (Signals.lower sixtyFifthLarge) (Pairs.far _)
end PlotScale

theorem sixtySixthWins : sixtyFifthEntry < sixtySixthEntry := by
  have h := sixtyFifthLarge
  have b : sixtyFifthEntry ≤ Signals.depth sixtyFifthEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth sixtyFifthEntry))
    PlotScale.sixtySixthJump

end
end TreeColors
