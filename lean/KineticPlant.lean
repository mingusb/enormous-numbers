import KineticListOps

namespace Kinetic
open Classical TreeColors.Garden
noncomputable section
universe u

def treeInk : Plant → Signal :=
  Plant.rec (motive_1:=fun _ => Signal) (motive_2:=fun _ => Signal)
    (fun j _ t => pair (digit j) t) (digit 0) (fun _ _ x l => pair x l)

theorem traceRoot (n : Nat) (l : List Plant) :
    treeInk (.root n l) = pair (digit n) (chainCode treeInk l) := by
  have t : Plant.rec_1 (motive_1:=fun _ => Signal) (motive_2:=fun _ => Signal)
      (fun j _ t => pair (digit j) t) (digit 0) (fun _ _ x l => pair x l) l = chainCode treeInk l := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [chainCode,←ih];rfl
  rw [← t]
  rfl

theorem inkInj (x : Plant) : ∀ y, treeInk x = treeInk y → x = y := by
  refine Plant.rec (motive_1:=fun x => ∀ y, treeInk x = treeInk y → x = y)
    (motive_2:=fun l => ∀ x ∈ l, ∀ y, treeInk x = treeInk y → x = y) ?_ ?_ ?_ x
  · rintro n l ih ⟨j,m⟩ h
    rw [traceRoot,traceRoot,pairEq] at h
    rw [digitEq.mp h.1,chainInj ih h.2]
  · simp
  intro a l h k x t
  rcases List.mem_cons.mp t with rfl|q
  · exact h
  exact k _ q

instance : Code Plant := ⟨treeInk,fun {x y} => inkInj x y⟩

def growsIn (w : Signal) := ∀ k, has (field Nat) k → ∀ l, chains w l → has w (pair k l)

theorem forest : field Plant = port (fun s => ∀ w, growsIn w → has w s) := by
  have p : growsIn (field Plant) := by
    intro k h l q
    obtain ⟨n,rfl⟩ := getField h
    obtain ⟨u,rfl⟩ := (listsAre _).mp q
    change has _ (pair (digit n) (chainCode treeInk u))
    rw [← traceRoot]
    exact sent (Plant.root n u)
  unfold field spread
  apply congrArg port
  funext s
  apply propext
  constructor
  · rintro ⟨t,rfl⟩ w h
    refine Plant.rec (motive_1:=fun t => has w (treeInk t))
      (motive_2:=fun l => chains w (chainCode treeInk l)) ?_ ?_ ?_ t
    · intro n l b
      rw [traceRoot]
      exact h _ (sent n) _ b
    · exact fun _ r _ => r
    intro a l b c y f g
    exact g _ _ b (c y f g)
  exact fun h => getField (α:=Plant) (h _ p)

theorem traceChains {ι : Sort u} {e x y : ι → Signal} {n m}
    (h : Trace e x n) (v : Trace e y m) :
    Tells e (fun i => chains (x i) (y i)) (n+m+120) := by
  let w := Trace.input e
  let a := Trace.input (extend e)
  let b := Trace.input (extend (extend e))
  have q := (h.relay.relay.relay.inside a.relay).ifThen
    ((w.relay.relay.inside b).ifThen (w.relay.relay.inside (a.relay.pair b)))
  have u := (w.inside (Trace.zero _)).ifThen
    (q.forallWire.forallWire.ifThen (w.inside v.relay))
  exact u.forallWire.grow (by omega)

theorem Area.sim_Garden_Plant : Area Plant 300 := by
  unfold Area
  rw [forest]
  let e := fun _ : Unit => digit 0
  let s := Trace.input e
  let w := Trace.input (extend e)
  let k := Trace.input (extend (extend e))
  let l := Trace.input (extend (extend (extend e)))
  have g := ((traceChains w.relay.relay l).ifThen (w.relay.relay.inside (k.relay.pair l))).forallWire
  have f := (((Trace.nats _).inside k).ifThen g).forallWire
  exact (f.ifThen (w.inside s.relay)).forallWire.toPort.grow (by decide)

theorem Built.sim_Garden_Plant_root : Built Plant.root 440 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs ((Area.sim_Garden_Plant.localize (fun _ : Unit => digit 0)).list.close)
    exact (((Routed.var _ Nat).wk (List Plant)).trace.pair
      (Routed.var _ (List Plant)).trace).eq (fun _ => (traceRoot _ _).symm)
  decide

end
end Kinetic
