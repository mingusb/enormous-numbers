import FusionLogic

namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

theorem Hit.pair {x : I → A} {y : I → B} (p : Hit s x n) (q : Hit s y k) :
    Hit s (fun i => (x i,y i)) (max n k+1) :=
  Seen.join p q in1_1

theorem Hit.fst {x : I → A × B} (p : Hit s x n) (a : Domain A k) (b : Domain B m) :
    Hit s (fun i => (x i).1) (max (max k m+1) n+1) := by
  refine Seen.change (((a.use s).join (b.use s) in0_2).join p in1_2) ?_
  intro i
  change ifPoint (Bin A × Bin B) (.point (put (x i).1,put (x i).2))
    (fun t => Dot.point t.1) = _
  rw [ifHere]
  rfl

theorem Hit.snd {x : I → A × B} (p : Hit s x n) (a : Domain A k) (b : Domain B m) :
    Hit s (fun i => (x i).2) (max (max k m+1) n+1) := by
  refine Seen.change (((a.use s).join (b.use s) in0_2).join p in1_3) ?_
  intro i
  change ifPoint (Bin A × Bin B) (.point (put (x i).1,put (x i).2))
    (fun t => Dot.point t.2) = _
  rw [ifHere]
  rfl

theorem Hit.inl {x : I → A} (p : Hit s x n) (b : Domain B k) :
    Hit s (fun i => Sum.inl (x i) : I → A ⊕ B) (max n k+1) :=
  Seen.join p (b.use s) in2_4

theorem Hit.inr {x : I → B} (p : Hit s x n) (a : Domain A k) :
    Hit s (fun i => Sum.inr (x i) : I → A ⊕ B) (max k n+1) :=
  Seen.join (a.use s) p in2_5

theorem Domain.emptyList (a : Domain A k) : Source ([] : List A) (k+1) :=
  fun u v => (a u v).turn in1_5

theorem Hit.cons {x : I → A} {y : I → List A} (p : Hit s x n) (q : Hit s y k) :
    Hit s (fun i => x i :: y i) (max n k+1) := by
  refine Seen.change (Seen.join p q in1_6) ?_
  intro i
  change ifPoint (List (Bin A)) (.point ((y i).map put)) (fun l => Dot.point (put (x i) :: l)) = _
  rw [ifHere]
  rfl

variable {pred : A → Prop}
theorem Domain.subtype (a : Domain A k) (h : Source pred n) :
    Domain (Subtype pred) (max k n+1) := by
  intro u v
  refine Seen.change ((a u v).join (h u v) in1_7) ?_
  intro _
  change ifPoint (Bin A → Ground Prop) (.point (put pred : Bin A → Ground Prop))
    (fun b => .space {x // (b x).down}) = _
  rw [ifHere]
  rfl

theorem Hit.val {x : I → Subtype pred} (g : Hit s x m) (a : Domain A k) (h : Source pred n) :
    Hit s (fun i => (x i).val) (max (max k n+1) m+1) := by
  refine Seen.change (((a.use s).join (h.use s) in0_2).join g in1_9) ?_
  intro i
  change ifPoint (Bin A → Ground Prop) (.point (put pred : Bin A → Ground Prop))
    (fun b => ifPoint {x // (b x).down} _ (fun z => .point z.val)) = _
  rw [ifHere]
  exact ifHere (put (x i)) (fun z => .point z.val)

theorem Hit.wrap {x : I → Subtype pred} (g : Hit s (fun i => (x i).val) m)
    (h : Source pred n) : Hit s x (max n m+1) := by
  refine Seen.change (Seen.join (h.use s) g in1_8) ?_
  intro i
  change ifPoint (Bin A → Ground Prop) (.point (put pred : Bin A → Ground Prop))
    (fun b => if e : (b (put (x i).val)).down then
      .point (⟨put (x i).val,e⟩ : {y // (b y).down}) else .blank) = _
  rw [ifHere]
  have r : pred (get A (put (x i).val)) := by rw [put_back];exact (x i).property
  change (put pred (put (x i).val)).down at r
  rw [dite_eq_left r]
  rfl

end
end Fusion
