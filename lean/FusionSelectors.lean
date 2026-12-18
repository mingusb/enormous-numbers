import FusionColumns

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
universe i
variable {I : Type i} {s : Lab I} {k n m j : Nat} {E : Nat → Type}
  [∀ d, Vessel (E d)]

theorem Cascade.lookup (e : Cascade E) {x : I → Nat} (z : Hit s x k) :
    Seen s (fun i => name (E (x i))) (max (max 8 k+1) 2+1) := by
  apply loop (a:=fun _ d => name (E d)) (e.ground.use s) _ z
  obtain ⟨p,h,_⟩ := labLeft s
  have a := collides in0_0 h h
  exact ⟨_,collides in0_3 a a,fun _ c => e.rise c⟩

theorem columnFiber {a : Particle} {s : Samples}
    (e : ∀ n, a (natural n :: s) = name (E n)) :
    fiber a s = fun n => Bin (E n) := by
  funext d
  rw [fiber,e]
  rfl

theorem Cascade.columns (e : Cascade E) : Domain (Column E) 11 := by
  intro α β
  let t := openLab α β
  obtain ⟨a,h,q⟩ := e.lookup (here t Nat)
  refine ⟨_,collides in1_10 h h,?_⟩
  intro i
  have b := columnFiber (E:=E) (s:=i) (a:=a) fun n => q (i,n)
  change Dot.space ((n : Nat) → fiber a i n) = _
  rw [b]
  rfl

theorem Cascade.peek (e : Cascade E) {x : I → Column E} {d : I → Nat}
    (p : Hit s x n) (a : Hit s d m) :
    Seen s (fun i => jar ((x i).val (d i))) (max 10 (max n m+1)+1) := by
  obtain ⟨b,h,q⟩ := e.lookup (here s Nat)
  obtain ⟨v,u,t⟩ := Seen.join p a in0_2
  refine ⟨_,collides in1_12 h u,?_⟩
  intro i
  have w := columnFiber (E:=E) (s:=s.feed i) (a:=b) fun n => q (i,n)
  rw [inspect,t]
  change ifPoint ((n : Nat) → fiber b (s.feed i) n) (jar (x i)) _ = _
  rw [w]
  change ifPoint ((n : Nat) → Bin (E n)) (.point (put (x i))) _ = _
  rw [ifHere]
  change ifPoint (Ground Nat) (.point (ULift.up (d i))) _ = _
  rw [ifHere]
  rfl

def agree (d : Nat) (x y : Column E) := x.val d = y.val d

theorem Cascade.matching (e : Cascade E) : Source (@agree E) 70 := by
  intro α β
  let t := openLab α β
  let s := push t Nat
  let u := push s (Column E)
  have r := ((here t Nat).under (Column E)).under (Column E)
  have x := e.peek ((here s (Column E)).under (Column E)) r
  have y := e.peek (here u (Column E)) r
  have p : Hit (push u (Column E)) (fun i => agree i.1.1.2 i.1.2 i.2) 15 := by
    refine Seen.change ((x.join y in0_12).weaken (n:=15) (by decide)) ?_
    exact fun i => Fusion.compare (i.1.2.val i.1.1.2) (i.2.val i.1.1.2)
  have z := e.columns
  have d := z.fn Domain.logic
  exact (Domain.num.lam (z.fn d) (z.lam d (z.lam Domain.logic p))).weaken (n:=70) (by decide)

theorem Cascade.baseValue (e : Cascade E) :
    Source (fun x : Column E => x.val 0) 30 := by
  intro α β
  let s := openLab α β
  have y := e.peek (here s (Column E)) ((Fusion.number 0).use _)
  exact (e.columns.lam e.ground y).weaken (n:=30) (by decide)

end
end Fusion.Bridge
