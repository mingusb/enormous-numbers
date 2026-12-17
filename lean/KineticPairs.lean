import KineticRewrite

namespace Kinetic
open Classical
noncomputable section
universe u

instance {A B : Type} [Code A] [Code B] : Code (A × B) where
  send p := pair (send p.1) (send p.2)
  exact h := Prod.ext (Code.exact (pairEq.mp h).1) (Code.exact (pairEq.mp h).2)

theorem pairsInside (A B : Type) [Code A] [Code B] :
    port (fun s => ∃ x y, has (field A) x ∧ has (field B) y ∧ pair x y = s) = field (A × B) := by
  unfold field spread
  apply congrArg port
  funext s
  apply propext
  constructor
  · rintro ⟨a,b,h,g,rfl⟩
    obtain ⟨x,rfl⟩ := getField (α:=A) h
    obtain ⟨y,rfl⟩ := getField (α:=B) g
    exact ⟨(x,y),rfl⟩
  rintro ⟨⟨x,y⟩,rfl⟩
  exact ⟨_,_,sent x,sent y,rfl⟩

variable {ι : Sort u} {e : ι → Signal} {A B : ι → Type}
  [ca : ∀ i, Code (A i)] [cb : ∀ i, Code (B i)] {n m : Nat}

theorem Zone.prod (h : Zone e A n) (g : Zone e B m) :
    Zone e (fun i => A i × B i) (n+m+70) := by
  let s := Trace.input e
  let x := Trace.input (extend e)
  let y := Trace.input (extend (extend e))
  have r := ((h.wire.relay.relay.relay.inside x.relay).both
    ((g.wire.relay.relay.relay.inside y).both ((x.relay.pair y).measure s.relay.relay)))
  exact (r.existsWire.existsWire.toPort.eq (y:=fun i => field (A i × B i))
    (fun i => pairsInside (A i) (B i))).grow (by omega)

theorem Area.prod {X Y : Type} [Code X] [Code Y] {n m}
    (h : Area X n) (g : Area Y m) : Area (X × Y) (n+1+(m+1)+70) :=
  ((h.localize (fun _ : Unit => digit 0)).prod (g.localize _)).close

theorem Live.paired (h : Zone e A n) (g : Zone e B m) :
    Live e (fun i => @Prod.mk (A i) (B i)) (n+m+16) := by
  have z := g.down h
  have q : Live (line (line e A) (fun i => B i.1))
      (fun j => (j.1.2,j.2)) 5 := (h.here.down z).wire.pair z.here.wire
  exact (h.lam (z.lam q)).bump (by omega)

theorem Live.fst (h : Zone e A n) (g : Zone e B m) :
    Live e (fun i => @Prod.fst (A i) (B i)) (n+m+80) := by
  let z := h.prod g
  have t : Live (line e (fun i => A i × B i)) (fun j => j.2.1) 2 :=
    z.here.wire.l.eq fun _ => leftPair _ _
  exact (z.lam t).bump (by omega)

theorem Live.snd (h : Zone e A n) (g : Zone e B m) :
    Live e (fun i => @Prod.snd (A i) (B i)) (n+m+80) := by
  let z := h.prod g
  have t : Live (line e (fun i => A i × B i)) (fun j => j.2.2) 2 :=
    z.here.wire.r.eq fun _ => rightPair _ _
  exact (z.lam t).bump (by omega)

theorem formField {X Y : Type} [Code X] [Code Y] {f : X → Y}
    (a : ∀ x, send x = send (f x)) (b : ∀ y, ∃ x, f x = y) :
    field X = field Y := by
  unfold field spread
  apply congrArg port
  funext s
  apply propext
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(a x).symm⟩
  rintro ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := b y
  exact ⟨_,a x⟩

theorem Zone.reframe (h : Zone e A n) (p : ∀ i, field (B i) = field (A i)) :
    Zone e B n := h.wire.eq fun i => (p i).symm

end
end Kinetic
