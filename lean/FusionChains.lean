import FusionPairs

namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

theorem Domain.singleOp (a : Domain A k) (c : (X : Type 8) → Dot)
    (h : onSpace c ∈ medium) (x : B) (e : c (Bin A) = jar x) :
    Source x (k+1) :=
  fun u v => ((a u v).turn h).change (fun _ => e)

theorem Domain.twoOp (a : Domain A k) (b : Domain B m) (c : (X Y : Type 8) → Dot)
    (h : onPair c ∈ medium) (x : C) (e : c (Bin A) (Bin B) = jar x) :
    Source x (max k m+1) :=
  fun u v => ((a u v).join (b u v) h).change (fun _ => e)

theorem lengthCode (a : List (Bin A)) : (a.map (get A)).length = a.length :=
  List.length_map _

theorem putMap (a : List (Bin A)) : (a.map (get A)).map put = a := by
  exact @Vessel.forth (List A) _ a

theorem putFn (f : Bin A → Bin B) (z : Bin A) : put (get (A → B) f (get A z)) = f z := by
  change put (get B (f (put (get A z)))) = _
  rw [put_forth,put_forth]

theorem Domain.len (a : Domain A k) : Source (@List.length A) (k+1) := by
  refine a.singleOp _ in4_0 _ ?_
  apply congrArg (@Dot.point (List (Bin A) → Ground Nat))
  funext l
  exact congrArg ULift.up (lengthCode l).symm

theorem Domain.append (a : Domain A k) :
    Source (fun l r : List A => l ++ r) (k+1) := by
  refine a.singleOp _ in4_1 _ ?_
  apply congrArg (@Dot.point (List (Bin A) → List (Bin A) → List (Bin A)))
  funext l r
  change l ++ r = ((l.map (get A)) ++ r.map (get A)).map put
  rw [List.map_append,putMap,putMap]

theorem Domain.mem (a : Domain A k) :
    Source (fun x (l : List A) => x ∈ l) (k+1) := by
  refine a.singleOp _ in4_2 _ ?_
  apply congrArg (@Dot.point (Bin A → List (Bin A) → Ground Prop))
  funext x l
  apply congrArg ULift.up
  change (x ∈ l) = (get A x ∈ l.map (get A))
  apply propext
  refine ⟨fun h => List.mem_map_of_mem h,?_⟩
  intro h
  obtain ⟨y,q,e⟩ := List.mem_map.mp h
  have t := congrArg put e
  rw [put_forth,put_forth] at t
  rwa [← t]

theorem Domain.atD (a : Domain A k) :
    Source (fun (l : List A) (i : Nat) x => l[i]?.getD x) (k+1) := by
  refine a.singleOp _ in4_3 _ ?_
  apply congrArg (@Dot.point (List (Bin A) → Ground Nat → Bin A → Bin A))
  funext l i x
  change l[i.down]?.getD x = put ((l.map (get A))[i.down]?.getD (get A x))
  rw [List.getElem?_map]
  cases l[i.down]? <;> exact (put_forth _).symm

theorem Domain.filter (a : Domain A k) :
    Source (fun (p : A → Prop) (l : List A) => l.filter (fun x => decide (p x))) (k+1) := by
  refine a.singleOp _ in4_4 _ ?_
  apply congrArg (@Dot.point ((Bin A → Ground Prop) → List (Bin A) → List (Bin A)))
  funext p l
  change (l.filter fun x => decide (p x).down) =
    ((l.map (get A)).filter fun x => decide (p (put x)).down).map put
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.filter_cons,put_forth]
    split <;> simp only [List.map_cons,put_forth,ih]

theorem Domain.map (a : Domain A k) (b : Domain B m) :
    Source (fun f => @List.map A B f) (max k m+1) := by
  refine a.twoOp b _ in4_5 _ ?_
  apply congrArg (@Dot.point ((Bin A → Bin B) → List (Bin A) → List (Bin B)))
  funext f l
  change l.map f = ((l.map (get A)).map (get (A → B) f)).map put
  simp only [List.map_map,Function.comp_def,putFn]

theorem Domain.flatMap (a : Domain A k) (b : Domain B m) :
    Source (fun f => @List.flatMap A B f) (max k m+1) := by
  refine a.twoOp b _ in4_6 _ ?_
  apply congrArg (@Dot.point ((Bin A → List (Bin B)) → List (Bin A) → List (Bin B)))
  funext f l
  change l.flatMap f = ((l.map (get A)).flatMap (get (A → List B) f)).map put
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append]
    rw [← ih]
    exact congrArg (· ++ l.flatMap f)
      (putFn (B:=List B) f x).symm

end
end Fusion
