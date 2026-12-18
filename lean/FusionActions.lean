import FusionSelectors

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
variable {E : Nat → Type} [∀ d, Vessel (E d)]
  {op : ∀ d, E (d+1) → E d → E d}

def acts (g : ∀ d, E (d+1) → E d → E d) (d : Nat) (f x y : Column E) :=
  g d (f.val (d+1)) (x.val d) = y.val d

theorem Cascade.evaluate (e : Cascade E)
    (law : ∀ d (f : E (d+1)) (x : E d),
      Fusion.evaluate (.pair (name (E d)) (jar f)) (jar x) = jar (op d f x)) :
    Source (acts op) 80 := by
  intro α β
  let t := openLab α β
  let s := push t Nat
  let u := push s (Column E)
  let v := push u (Column E)
  have r := (((here t Nat).under (Column E)).under (Column E)).under (Column E)
  have f := e.peek (((here s (Column E)).under (Column E)).under (Column E)) r.advance
  have x := e.peek ((here u (Column E)).under (Column E)) r
  have y := e.peek (here v (Column E)) r
  have q := (((e.lookup r).join f in0_2).join x in0_4).join y in0_12
  have p : Hit (push v (Column E)) (fun i => acts op i.1.1.1.2 i.1.1.2 i.1.2 i.2) 25 := by
    refine Seen.change (q.weaken (n:=25) (by decide)) ?_
    intro i
    dsimp only
    rw [law,Fusion.compare]
    rfl
  have z := e.columns
  have d := z.fn Domain.logic
  exact (Domain.num.lam (z.fn (z.fn d))
    (z.lam (z.fn d) (z.lam d (z.lam Domain.logic p)))).weaken (n:=80) (by decide)

abbrev Wires := Column Lane
abbrev Tower := Column Tier

theorem columnLane : Domain Wires 11 := lanes.columns
theorem columnTier : Domain Tower 11 := levels.columns

theorem wireAction : Source (acts useLane) 80 := lanes.evaluate laneApply
theorem towerAction : Source (acts useTier) 80 := levels.evaluate tierApply

theorem wireBase : Source (fun x : Wires => (x.val 0 : Nat)) 30 := lanes.baseValue
theorem rootBase : Source (fun x : Tower => (x.val 0 : Tree)) 30 := levels.baseValue

end
end Fusion.Bridge
