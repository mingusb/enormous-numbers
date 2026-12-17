import ColorTable

/-! Construct actual finite models by taking the greatest fixed point
of a monotone table update on a finite carrier. -/
namespace TreeColors
noncomputable section
namespace Table
open Machine

variable {D : Type} {b : Base D} {R S : Facts D}

theorem monotone (l : ∀ a c d v, R a c d v → S a c d v) {e x y z w}
    (h : Holds b R e x y z w) : Holds b S e x y z w := by
  induction h with
  | lit => exact .lit
  | vx => exact .vx
  | vy => exact .vy
  | vz => exact .vz
  | up _ p a => exact .up a p
  | down _ p a => exact .down a p
  | times _ _ p a c => exact .times a c p
  | yes _ _ a c => exact .yes a c
  | no _ p _ a c => exact .no a p c
  | call _ _ _ p a c d => exact .call a c d (l _ _ _ _ p)

def greatest (b : Base D) (p : Expr) : Facts D :=
  fun x y z w => ∃ R : Facts D, (∀ a c d v, R a c d v → Holds b R p a c d v) ∧ R x y z w

theorem fixed (b : Base D) (p : Expr) : Fixed b p (greatest b p) := by
  have unfoldR (x y z w : D) (r : greatest b p x y z w) :
      Holds b (greatest b p) p x y z w := by
    obtain ⟨R,h,t⟩ := r
    exact monotone (S:=greatest b p) (R:=R) (fun _ _ _ _ e => ⟨R,h,e⟩) (h _ _ _ _ t)
  intro x y z w
  refine ⟨unfoldR x y z w,?_⟩
  intro h
  exact ⟨Holds b (greatest b p) p,fun _ _ _ _ t => monotone unfoldR t,h⟩

def usual (m : Nat) : Base (Fin (m+1)) where
  z := 0
  S a b := b.val = a.val+1
  add a b c := c.val = a.val + b.val
  mul a b c := c.val = a.val * b.val

theorem usualLaws (m : Nat) : Laws (usual m) := by
  constructor <;> simp only [usual,Fin.val_zero,Nat.add_zero,Nat.mul_zero]
  · intro a e;omega
  · intro a c d x y; exact Fin.ext (by omega)
  · exact fun h => Fin.ext h
  · intro a c e d p q
    refine ⟨⟨a.val+c.val,by omega⟩,rfl,?_⟩
    change d.val = a.val+c.val+1
    omega
  · exact fun h => Fin.ext h
  intro a c e d p q
  rw [p,Nat.mul_succ] at q
  exact ⟨⟨a.val*c.val,by omega⟩,rfl,q⟩

theorem usualNum {m n} (x : Fin (m+1)) (h : x.val = n) : Num (usual m) n x := by
  induction n generalizing x with
  | zero => exact Fin.ext h
  | succ n ih => exact ⟨⟨n,by omega⟩,ih _ rfl,h⟩

def Fits (m : Nat) (p e : Expr) (a b c v : Nat) :=
  ∀ x y z : Fin (m+1), x.val = a → y.val = b → z.val = c →
    ∃ u, u.val = v ∧ Holds (usual m) (greatest (usual m) p) e x y z u

theorem enough {p e a b c v} (h : Eval p e a b c v) :
    ∃ t, ∀ m ≥ t, Fits m p e a b c v := by
  induction h with
  | lit => exact ⟨0,fun _ _ _ _ _ _ _ _ => ⟨0,rfl,.lit⟩⟩
  | vx => exact ⟨0,fun _ _ x _ _ a _ _ => ⟨x,a,.vx⟩⟩
  | vy => exact ⟨0,fun _ _ _ y _ _ b _ => ⟨y,b,.vy⟩⟩
  | vz => exact ⟨0,fun _ _ _ _ z _ _ c => ⟨z,c,.vz⟩⟩
  | @up _ _ _ _ u _ ih =>
    obtain ⟨k,l⟩ := ih
    refine ⟨k+u+1,?_⟩
    intro m h x y z a b c
    obtain ⟨w,s,r⟩ := l m (by omega) x y z a b c
    exact ⟨⟨u+1,by omega⟩,rfl,.up r (congrArg Nat.succ s.symm)⟩
  | @down _ _ _ _ u _ ih =>
    obtain ⟨k,l⟩ := ih
    refine ⟨k,?_⟩
    intro m h x y z a b c
    obtain ⟨w,s,r⟩ := l m h x y z a b c
    cases u with
    | zero => exact ⟨0,rfl,.down r (.inl ⟨Fin.ext s,rfl⟩)⟩
    | succ u => exact ⟨⟨u,by omega⟩,rfl,.down r (.inr s)⟩
  | @product _ _ _ _ _ i j _ _ left right =>
    obtain ⟨k,l⟩ := left
    obtain ⟨d,e⟩ := right
    refine ⟨k+d+i*j,?_⟩
    intro m h x y z a b c
    obtain ⟨u,hu,r⟩ := l m (by omega) x y z a b c
    obtain ⟨v,hv,s⟩ := e m (by omega) x y z a b c
    exact ⟨⟨i*j,by omega⟩,rfl,.times r s (show i*j = u.val*v.val by rw [hu,hv])⟩
  | yes _ _ left right =>
    obtain ⟨k,l⟩ := left
    obtain ⟨d,e⟩ := right
    refine ⟨k+d,?_⟩
    intro m h x y z a b c
    obtain ⟨u,hu,r⟩ := l m (by omega) x y z a b c
    obtain ⟨v,hv,s⟩ := e m (by omega) x y z a b c
    have w : u = (usual m).z := Fin.ext hu
    subst u
    exact ⟨v,hv,.yes r s⟩
  | no _ _ left right =>
    obtain ⟨k,l⟩ := left
    obtain ⟨d,e⟩ := right
    refine ⟨k+d,?_⟩
    intro m h x y z a b c
    obtain ⟨u,hu,r⟩ := l m (by omega) x y z a b c
    obtain ⟨v,hv,s⟩ := e m (by omega) x y z a b c
    exact ⟨v,hv,.no r (fun w => by rw [w] at hu; cases hu) s⟩
  | run _ _ _ _ i j k t =>
    obtain ⟨b₁,h₁⟩ := i
    obtain ⟨b₂,h₂⟩ := j
    obtain ⟨b₃,h₃⟩ := k
    obtain ⟨b₄,h₄⟩ := t
    refine ⟨b₁+b₂+b₃+b₄,?_⟩
    intro m h x y z a b c
    obtain ⟨u,hu,r⟩ := h₁ m (by omega) x y z a b c
    obtain ⟨v,hv,s⟩ := h₂ m (by omega) x y z a b c
    obtain ⟨w,hw,t⟩ := h₃ m (by omega) x y z a b c
    obtain ⟨q,hq,o⟩ := h₄ m (by omega) u v w hu hv hw
    exact ⟨q,hq,.call r s t ((fixed _ _ u v w q).mpr o)⟩

theorem existsModel {p e n v} (h : Eval p e n 0 0 v) : ∃ m, Model n p e m := by
  obtain ⟨k,l⟩ := enough h
  let m := k+n
  let x : Fin (m+1) := ⟨n,by omega⟩
  obtain ⟨u,_,p⟩ := l m (by omega) x 0 0 rfl rfl rfl
  exact ⟨m+1,usual m,_,usualLaws m,fixed _ _,x,u,usualNum x rfl,p⟩

theorem bound {n : Nat} (h : 2 ≤ n) :
    Peak (fun m => ∃ p e, Score n p e m) (best n) ∧ Machine.best n < best n := by
  let pairs := (pool n).flatMap (fun p => (pool n).map (Prod.mk p))
  obtain ⟨t,u⟩ := boundOn pairs (fun s => Score n s.1 s.2)
    (fun _ _ _ a c => Nat.le_antisymm (a.2.2 _ c.2.1) (c.2.2 _ a.2.1))
  have all (i : Nat) (w : ∃ p e, Score n p e i) : i ≤ t := by
    obtain ⟨a,b,l⟩ := w
    have sz := l.1
    exact u (a,b) (List.mem_flatMap.mpr ⟨a,cover n _ (by omega),List.mem_map.mpr
      ⟨b,cover n _ (by omega),rfl⟩⟩) i l
  obtain ⟨p,e,small,w⟩ := (bestSpec h).1
  obtain ⟨m,a,g⟩ := naturalsLeast (Model n p e) (existsModel w)
  have high := hasPeak all ⟨m,p,e,small,a,g⟩
  exact ⟨high,Nat.lt_of_lt_of_le (forcedSize w a) (high.2 _ ⟨p,e,small,a,g⟩)⟩

end Table

theorem eleventhLarge : 64 ≤ eleventhEntry :=
  Nat.le_trans tenthLarge (Nat.le_of_lt eleventhWins)

namespace PlotScale

theorem twelfthJump : repeatOp unit (unit eleventhEntry) eleventhEntry < twelfthEntry :=
  Nat.lt_trans (Machine.lower eleventhLarge)
    (Table.bound (Nat.le_trans (by decide : 2 ≤ 64) eleventhLarge)).2

end PlotScale

theorem twelfthWins : eleventhEntry < twelfthEntry :=
  have h : 4 ≤ eleventhEntry := Nat.le_trans (by decide : 4 ≤ 64) eleventhLarge
  Nat.lt_trans (PlotScale.steps h (Nat.lt_trans
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) h) (PlotScale.rise h))) PlotScale.twelfthJump

end
end TreeColors
