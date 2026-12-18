import FusionExposure

namespace Fusion
open Classical
noncomputable section

theorem base0 : basic ∈ recipes := List.mem_cons_self
theorem in0_0 : first ∈ medium :=
  useKit base0 (List.mem_cons_self)
theorem in0_1 : shift ∈ medium :=
  useKit base0 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_2 : cross Dot.pair ∈ medium :=
  useKit base0 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_3 : cross arrows ∈ medium :=
  useKit base0 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_4 : cross evaluate ∈ medium :=
  useKit base0 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_5 : bind ∈ medium :=
  useKit base0 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_6 : stock Nat ∈ medium :=
  useKit base0 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_7 : stock Prop ∈ medium :=
  useKit base0 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_8 : prepared 0 ∈ medium :=
  useKit base0 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_9 : prepared Nat.succ ∈ medium :=
  useKit base0 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_10 : prepared True ∈ medium :=
  useKit base0 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_11 : touch inverseTest ∈ medium :=
  useKit base0 (by (iterate 11 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_12 : cross same ∈ medium :=
  useKit base0 (by (iterate 12 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_13 : cross decideAt ∈ medium :=
  useKit base0 (by (iterate 13 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_14 : every ∈ medium :=
  useKit base0 (by (iterate 14 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in0_15 : singleton ∈ medium :=
  useKit base0 (by (iterate 15 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base1 : structures ∈ recipes := by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self
theorem in1_0 : cross pairSpace ∈ medium :=
  useKit base1 (List.mem_cons_self)
theorem in1_1 : cross pairPoint ∈ medium :=
  useKit base1 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_2 : cross (splitPoint true) ∈ medium :=
  useKit base1 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_3 : cross (splitPoint false) ∈ medium :=
  useKit base1 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_4 : touch chainSpace ∈ medium :=
  useKit base1 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_5 : touch empty ∈ medium :=
  useKit base1 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_6 : cross insert ∈ medium :=
  useKit base1 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_7 : cross cut ∈ medium :=
  useKit base1 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_8 : cross select ∈ medium :=
  useKit base1 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_9 : cross forget ∈ medium :=
  useKit base1 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_10 : series ∈ medium :=
  useKit base1 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_11 : tabulate ∈ medium :=
  useKit base1 (by (iterate 11 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in1_12 : inspect ∈ medium :=
  useKit base1 (by (iterate 12 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base2 : shapes ∈ recipes := by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self
theorem in2_0 : stock Empty ∈ medium :=
  useKit base2 (List.mem_cons_self)
theorem in2_1 : stock Unit ∈ medium :=
  useKit base2 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in2_2 : prepared () ∈ medium :=
  useKit base2 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in2_3 : cross alternative ∈ medium :=
  useKit base2 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in2_4 : cross leftIn ∈ medium :=
  useKit base2 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in2_5 : cross rightIn ∈ medium :=
  useKit base2 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in2_6 : touch (withFour fun A B C D => .space (Shape A B C D)) ∈ medium :=
  useKit base2 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in2_7 : touch (withFour fun A B C D => .point (@Shape.atom A B C D)) ∈ medium :=
  useKit base2 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in2_8 : touch (withFour fun A B C D => .point (@Shape.pendant A B C D)) ∈ medium :=
  useKit base2 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in2_9 : touch (withFour fun A B C D => .point (@Shape.bridge A B C D)) ∈ medium :=
  useKit base2 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in2_10 : touch (withFour fun A B C D => .point (fun w (f : Ground Nat → Shape A B C D) => Shape.spray w fun i => f (.up i))) ∈ medium :=
  useKit base2 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base3 : [cycle] ∈ recipes := by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self
theorem in3_0 : cycle ∈ medium :=
  useKit base3 (List.mem_cons_self)

theorem base4 : chainsKit ∈ recipes := by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self
theorem in4_0 : (onSpace fun A => .point (fun l : List A => ULift.up.{8} l.length)) ∈ medium :=
  useKit base4 (List.mem_cons_self)
theorem in4_1 : (onSpace fun A => .point (fun l r : List A => l ++ r)) ∈ medium :=
  useKit base4 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in4_2 : (onSpace fun A => .point (fun x (l : List A) => ULift.up.{8} (x ∈ l))) ∈ medium :=
  useKit base4 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in4_3 : (onSpace fun A => .point (fun (l : List A) (i : Ground Nat) (x : A) =>
       (l[i.down]?).getD x)) ∈ medium :=
  useKit base4 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in4_4 : (onSpace fun A => .point (fun (p : A → Ground Prop) (l : List A) =>
       l.filter (fun x => decide (p x).down))) ∈ medium :=
  useKit base4 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in4_5 : (onPair fun A B => .point (fun f => @List.map A B f)) ∈ medium :=
  useKit base4 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in4_6 : (onPair fun A B => .point (fun f => @List.flatMap A B f)) ∈ medium :=
  useKit base4 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base5 : arithmetic ∈ recipes := by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self
theorem in5_0 : prepared Nat.add ∈ medium :=
  useKit base5 (List.mem_cons_self)
theorem in5_1 : prepared Nat.sub ∈ medium :=
  useKit base5 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_2 : prepared Nat.mul ∈ medium :=
  useKit base5 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_3 : prepared Nat.div ∈ medium :=
  useKit base5 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_4 : prepared Nat.mod ∈ medium :=
  useKit base5 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_5 : prepared Nat.pow ∈ medium :=
  useKit base5 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_6 : prepared (min : Nat → Nat → Nat) ∈ medium :=
  useKit base5 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_7 : prepared (max : Nat → Nat → Nat) ∈ medium :=
  useKit base5 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_8 : prepared (fun a b : Nat => a ≤ b) ∈ medium :=
  useKit base5 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_9 : prepared (fun a b : Nat => a < b) ∈ medium :=
  useKit base5 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_10 : prepared List.range ∈ medium :=
  useKit base5 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_11 : prepared (fun p : Prop => decide p) ∈ medium :=
  useKit base5 (by (iterate 11 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_12 : stock Bool ∈ medium :=
  useKit base5 (by (iterate 12 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_13 : prepared false ∈ medium :=
  useKit base5 (by (iterate 13 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in5_14 : prepared true ∈ medium :=
  useKit base5 (by (iterate 14 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base6 : pureSamples ∈ recipes := by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self
theorem in6_0 : prepared (vial ()) ∈ medium :=
  useKit base6 (List.mem_cons_self)
theorem in6_1 : prepared (vial false) ∈ medium :=
  useKit base6 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in6_2 : prepared (vial true) ∈ medium :=
  useKit base6 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in6_3 : prepared (vial True) ∈ medium :=
  useKit base6 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in6_4 : prepared (vial False) ∈ medium :=
  useKit base6 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in6_5 : prepared (@vial Nat) ∈ medium :=
  useKit base6 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in6_6 : prepared (vial Prop) ∈ medium :=
  useKit base6 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in6_7 : prepared (vial Unit) ∈ medium :=
  useKit base6 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in6_8 : prepared (vial Bool) ∈ medium :=
  useKit base6 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in6_9 : prepared (vial Nat) ∈ medium :=
  useKit base6 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)
theorem in6_10 : prepared (vial Int) ∈ medium :=
  useKit base6 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)

end
end Fusion
