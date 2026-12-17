import KineticArithmetic
import ColorAllKinds

/-! The old tree game is used only in the comparison. Its rules are
absent from the line, the channel operations and the feedback clock. -/
namespace Kinetic
open Classical TreeColors
noncomputable section

def imprint : Tree → Signal
  | ⟨_,f⟩ => spread (fun i => imprint (f i))

theorem imprints (a b : Tree) : imprint a = imprint b ↔ twin a b := by
  induction a generalizing b with
  | mk A f ih =>
    cases b with
    | mk B g =>
      rw [imprint,imprint,twin]
      constructor
      · intro e
        constructor
        · intro i
          have w := (inSpread (fun i => imprint (f i)) _).mpr ⟨i,rfl⟩
          rw [e,inSpread (fun i => imprint (g i))] at w
          obtain ⟨j,q⟩ := w
          exact ⟨j,(ih i _).mp q.symm⟩
        intro j
        have w := (inSpread (fun j => imprint (g j)) _).mpr ⟨j,rfl⟩
        rw [← e,inSpread (fun i => imprint (f i))] at w
        obtain ⟨i,q⟩ := w
        exact ⟨i,(ih i _).mp q⟩
      intro h
      unfold spread
      apply congrArg port
      funext t
      apply propext
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨j,v⟩ := h.1 i
        exact ⟨j,((ih i _).mpr v).symm⟩
      rintro ⟨j,rfl⟩
      obtain ⟨i,v⟩ := h.2 j
      exact ⟨i,(ih i _).mpr v⟩

def shape : Setoid Tree := ⟨twin,twinSelf,twinFlip,twinChain⟩
def Crown := Quotient shape
def wrap (x : Tree) : Crown := Quotient.mk shape x
def imageOf : Crown → Signal := Quotient.lift imprint (fun a b e => (imprints a b).mpr e)

theorem wrapEvery (y : Crown) : ∃ t, wrap t = y :=
  Quotient.inductionOn y (fun t => ⟨t,rfl⟩)

theorem wrapped {a b} : wrap a = wrap b ↔ twin a b :=
  ⟨fun e => @Quotient.exact _ shape _ _ e,fun e => @Quotient.sound _ shape _ _ e⟩

instance : Code Crown where
  send := imageOf
  exact := by
    intro x y h
    obtain ⟨a,rfl⟩ := wrapEvery x
    obtain ⟨b,rfl⟩ := wrapEvery y
    exact wrapped.mpr ((imprints _ _).mp h)

def childOf (a b : Crown) := has (send b) (send a)

theorem wrappedEdge (a b) : childOf (wrap a) (wrap b) ↔ edge a b := by
  cases b with
  | mk B g =>
    change has (imprint ⟨B,g⟩) (imprint a) ↔ ∃ j, twin a (g j)
    rw [imprint,inSpread (fun i => imprint (g i))]
    exact exists_congr (fun j => eq_comm.trans (imprints a (g j)))

def coversAs (S D f : Signal) :=
  S = port (fun x => ∃ i, has D i ∧ look f i = x)

def closed (w : Signal) :=
  ∀ a, has labels a → ∀ f, (∀ i, has (tokens a) i → has w (look f i)) →
    ∀ s, coversAs s (tokens a) f → has w s

theorem fill (A : Type) (f : Signal) :
    port (fun x => ∃ i, has (tokens (tag A)) i ∧ look f i = x) =
    spread (fun i : A => look f (token A i)) := by
  unfold spread
  apply congrArg port
  funext x
  apply propext
  have key (s) : has (tokens (tag A)) s ↔ ∃ i, token A i = s := by
    rw [← labeled]
    exact inSpread (token A) s
  constructor
  · rintro ⟨s,t,rfl⟩
    obtain ⟨i,rfl⟩ := (key _).mp t
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,(key _).mpr ⟨i,rfl⟩,rfl⟩

theorem onTag (A : Type) (s) : has (tokens (tag A)) s ↔ ∃ i, token A i = s := by
  rw [← labeled]
  exact inSpread (token A) s

theorem closedField : closed (field Crown) := by
  intro a p f h s z
  rw [← tags] at p
  obtain ⟨A,rfl⟩ := getField p
  have y (i : A) : ∃ t : Tree, imprint t = look f (token A i) := by
    obtain ⟨t,u⟩ := getField (h _ ((onTag A _).mpr ⟨i,rfl⟩))
    obtain ⟨v,rfl⟩ := wrapEvery t
    exact ⟨v,u⟩
  unfold coversAs at z
  change s = port (fun x => ∃ i, has (tokens (tag A)) i ∧ look f i = x) at z
  rw [z,fill]
  have q : imprint ⟨A,fun i => choose (y i)⟩ = spread (fun i : A => look f (token A i)) := by
    rw [imprint]
    exact congrArg spread (funext (fun i => choose_spec (y i)))
  rw [← q]
  exact sent (wrap ⟨A,fun i => choose (y i)⟩)

theorem contains {w} (h : closed w) (t : Tree) : has w (imprint t) := by
  induction t with
  | mk A g ih =>
    letI : Code A := asToken A
    let f := graph (fun i => imprint (g i))
    have q (i : A) : look f (token A i) = imprint (g i) := readGraph _ i
    apply h (tag A) (by rw [← tags]; exact sent A) f
    · intro i u
      obtain ⟨j,rfl⟩ := (onTag A _).mp u
      rw [q]
      exact ih j
    unfold coversAs
    rw [fill,imprint]
    exact congrArg spread (funext (fun i => (q i).symm))

theorem crownField : field Crown = port (fun s => ∀ w, closed w → has w s) := by
  unfold field spread
  apply congrArg port
  funext s
  apply propext
  constructor
  · rintro ⟨x,rfl⟩ w h
    obtain ⟨t,rfl⟩ := wrapEvery x
    exact contains h t
  exact fun h => getField (α:=Crown) (h _ closedField)

end
end Kinetic
