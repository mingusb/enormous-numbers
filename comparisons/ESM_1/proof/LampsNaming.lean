import Sixteen

namespace TreeColors
open Classical
noncomputable section

/-- Order and duplicate branches are invisible to the players. -/
def twin : Tree → Tree → Prop
  | ⟨_,f⟩, ⟨_,g⟩ =>
    (∀ i, ∃ j, twin (f i) (g j)) ∧ (∀ j, ∃ i, twin (f i) (g j))

def edge (a b : Tree) := ∃ j, twin a (b.child j)

def stair (n : Nat) : Tree := ⟨Fin n, fun i => stair i.val⟩
termination_by n
decreasing_by exact i.isLt

def board (k : Nat) (s : Scene) : Board k :=
  fun i j => (twin (s i.val) (s j.val), edge (s i.val) (s j.val))

def color : (d k : Nat) → Scene → Palette d k
  | 0,k,s => board k s
  | d+1,k,s => (board k s, fun c => ∃ x, color d (k+1) (add x s) = c)

def shade (d n : Nat) : Palette d 1 := color d 1 (fun _ => stair n)

def Covered (A : Type) := ∃ xs : List A, ∀ x, x ∈ xs

private theorem pairs {A B : Type} (a : Covered A) (b : Covered B) : Covered (A × B) := by
  obtain ⟨xs,u⟩ := a
  obtain ⟨ys,v⟩ := b
  refine ⟨xs.flatMap (fun x => ys.map (Prod.mk x)),?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,u x,List.mem_map.mpr ⟨y,v y,rfl⟩⟩

private theorem maps {A B : Type} [Inhabited B] (a : Covered A) (b : Covered B) :
    Covered (A → B) := by
  obtain ⟨xs,u⟩ := a
  obtain ⟨ys,v⟩ := b
  have gen (l : List A) : ∃ fs : List (A → B), ∀ f : A → B,
      ∃ g ∈ fs, ∀ x ∈ l, g x = f x := by
    induction l with
    | nil => exact ⟨[default],fun _ => ⟨default,by simp,by simp⟩⟩
    | cons x l ih =>
      obtain ⟨fs,w⟩ := ih
      let put := fun (g : A → B) (z : B) (t : A) => if t = x then z else g t
      refine ⟨fs.flatMap (fun g => ys.map (put g)),fun f => ?_⟩
      obtain ⟨g,e,h⟩ := w f
      refine ⟨put g (f x),List.mem_flatMap.mpr ⟨g,e,List.mem_map.mpr ⟨_,v (f x),rfl⟩⟩,?_⟩
      intro t ht
      by_cases eq : t = x
      · simp [put,eq]
      · exact (ite_eq_right eq).trans (h t ((List.mem_cons.mp ht).resolve_left eq))
  obtain ⟨fs,w⟩ := gen xs
  refine ⟨fs,fun f => ?_⟩
  obtain ⟨g,e,h⟩ := w f
  exact (show g = f from funext fun x => h x (u x)) ▸ e

private theorem flags : Covered Prop := by
  refine ⟨[True,False],fun t => ?_⟩
  by_cases h : t <;> simp [h]

private theorem boards (k : Nat) : Covered (Board k) := by
  have a : Covered (Fin k) := ⟨List.ofFn id,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩
  exact maps a (maps a (pairs flags flags))

theorem finiteColors (d k : Nat) : Covered (Palette d k) := by
  induction d generalizing k with
  | zero => exact boards k
  | succ d ih => exact pairs (boards k) (maps (ih (k+1)) flags)

def Complete {A : Type} (f : Nat → A) (b : Nat) :=
  ∀ n, ∃ i < b, f i = f n

theorem completion {A : Type} (a : Covered A) (f : Nat → A) : ∃ b, Complete f b := by
  have aux (l : List A) : ∃ b, ∀ n, f n ∈ l → ∃ i < b, f i = f n := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons x l ih =>
      obtain ⟨b,h⟩ := ih
      by_cases seen : ∃ t, f t = x
      · obtain ⟨t,z⟩ := seen
        refine ⟨b+t+1,fun n hn => ?_⟩
        rcases List.mem_cons.mp hn with e | e
        · exact ⟨t,by omega,z.trans e.symm⟩
        obtain ⟨i,r,y⟩ := h n e
        exact ⟨i,by omega,y⟩
      exact ⟨b,fun n hn => h n ((List.mem_cons.mp hn).resolve_left (fun e => seen ⟨n,e⟩))⟩
  obtain ⟨xs,w⟩ := a
  obtain ⟨b,h⟩ := aux xs
  exact ⟨b,fun n => h n (w _)⟩

def fresh (d n : Nat) := ∀ i < n, shade d i ≠ shade d n

def prefixSum (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum d n + if fresh d n then 2^n else 0

theorem later {d b : Nat} (h : Complete (shade d) b) (n : Nat) (l : b ≤ n) :
    ¬fresh d n := by
  obtain ⟨i,p,q⟩ := h n
  exact fun u => u i (Nat.lt_of_lt_of_le p l) q

theorem stable {d b : Nat} (h : Complete (shade d) b) (n : Nat) (l : b ≤ n) :
    prefixSum d n = prefixSum d b := by
  induction l with
  | refl => rfl
  | step l ih => rw [prefixSum,ite_eq_right (later h _ l),Nat.add_zero,ih]

def limit (d : Nat) := choose (completion (finiteColors d 1) (shade d))

theorem finalPrefix (d : Nat) : Complete (shade d) (limit d) :=
  choose_spec (completion (finiteColors d 1) (shade d))

/-- An ordinary natural number, uniquely determined by the colors. -/
def mask (d : Nat) := prefixSum d (limit d)

theorem independent {d b : Nat} (h : Complete (shade d) b) :
    mask d = prefixSum d b := by
  unfold mask
  rcases Nat.le_total b (limit d) with p|p
  · exact stable h _ p
  exact (stable (finalPrefix d) _ p).symm

theorem prefixGrows (d : Nat) {m n : Nat} (l : m ≤ n) :
    prefixSum d m ≤ prefixSum d n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [prefixSum]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem bitBound {d n : Nat} (h : fresh d n) : 2^n ≤ mask d := by
  have stop : n < limit d := Nat.lt_of_not_ge (fun le => later (finalPrefix d) n le h)
  apply Nat.le_trans _ (prefixGrows d (show n+1 ≤ limit d from stop))
  rw [prefixSum,ite_eq_left h]
  exact Nat.le_add_left ..

theorem sameBoard {d k : Nat} {s t : Scene} (h : color d k s = color d k t) :
    board k s = board k t := by
  cases d with
  | zero => exact h
  | succ => exact congrArg Prod.fst h

theorem reply {d k : Nat} {s t : Scene} (h : color (d+1) k s = color (d+1) k t)
    (x : Tree) : ∃ y, color d (k+1) (add y t) = color d (k+1) (add x s) := by
  have eq := congrFun (congrArg Prod.snd h) (color d (k+1) (add x s))
  exact Eq.mp eq ⟨x,rfl⟩

def depthMask : Nat := mask (2^512)
end
end TreeColors
namespace TreeColors
open Classical
noncomputable section

theorem twinSelf (a : Tree) : twin a a := by
  induction a with
  | mk _ f ih =>
    rw [twin]
    exact ⟨fun i => ⟨i,ih i⟩,fun i => ⟨i,ih i⟩⟩

theorem twinFlip {a b : Tree} (h : twin a b) : twin b a := by
  induction a generalizing b with
  | mk _ f ih =>
    cases b with
    | mk _ g =>
      rw [twin] at h ⊢
      constructor
      · intro j
        obtain ⟨i,r⟩ := h.2 j
        exact ⟨i,ih i r⟩
      intro i
      obtain ⟨j,r⟩ := h.1 i
      exact ⟨j,ih i r⟩

theorem twinChain {a b c : Tree} (h : twin a b) (l : twin b c) : twin a c := by
  induction a generalizing b c with
  | mk _ f ih =>
    cases b with
    | mk _ g =>
      cases c with
      | mk _ p =>
        rw [twin] at h l ⊢
        constructor
        · intro i
          obtain ⟨j,r⟩ := h.1 i
          obtain ⟨k,s⟩ := l.1 j
          exact ⟨k,ih i r s⟩
        intro k
        obtain ⟨j,s⟩ := l.2 k
        obtain ⟨i,r⟩ := h.2 j
        exact ⟨i,ih i r s⟩
end
end TreeColors
namespace Kinetic
noncomputable section
universe u v w
variable {ι : Sort u} {e : ι → Signal} {α : Sort v} {β : Sort w}
    [Code α] [Code β] {x y : ι → α} {t : α} {n m : Nat}

theorem Tells.routed {p : ι → Prop} (h : Tells e p n) : Routed e p n := h
end
end Kinetic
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
namespace Kinetic
open Classical
noncomputable section
universe u
variable {ι : Sort u} {e x : ι → Signal} {p : PSigma (fun _ : ι => Signal) → Prop} {n m : Nat}

theorem Trace.tap (t : Trace e x n) : Trace e (fun i => tokens (x i)) (n+1) :=
  (t.after (Trace.orig (f:=tokens) (by simp [starts]) _)).grow (by omega)

theorem Trace.labels (e : ι → Signal) : Trace e (fun _ => Kinetic.labels) 0 :=
  Trace.orig (f:=fun _ => Kinetic.labels) (by simp [starts]) e

theorem Tells.closedTest (t : Trace e x n) :
    Tells e (fun i => closed (x i)) (2*n+200) := by
  let A := Trace.input e
  let F := Trace.input (extend e)
  let j := Trace.input (extend (extend e))
  let i := Trace.input (extend (extend (extend (extend e))))
  have q := ((A.tap.relay.relay.inside j).ifThen
    (t.relay.relay.relay.inside (F.relay.observe j))).forallWire
  have r := ((A.tap.relay.relay.relay.relay.inside i).both
    ((F.relay.relay.relay.observe i).measure (Trace.input _).relay)).existsWire.toPort
  have v := ((j.measure r).ifThen (t.relay.relay.relay.inside j)).forallWire
  exact (((Trace.labels _ |>.inside A).ifThen
    (q.ifThen v).forallWire).forallWire).grow (by omega)

theorem Area.crown : Area Crown 600 := by
  unfold Area
  rw [crownField]
  let s := Trace.input (fun _ : Unit => digit 0)
  let w := Trace.input (extend (fun _ : Unit => digit 0))
  exact (((Tells.closedTest w).ifThen (w.inside s.relay)).forallWire.toPort).grow (by decide)

theorem Built.child : Built childOf 1220 := by
  apply Built.grow
  · apply Routed.abs Area.crown
    apply Routed.abs Area.crown
    exact ((Routed.var _ Crown).trace.inside (((Routed.var _ Crown).wk Crown).trace)).routed
  decide
end
end Kinetic
namespace Kinetic
open Classical TreeColors
noncomputable section

theorem crownExt {a b : Crown} (h : ∀ u, childOf u a ↔ childOf u b) : a = b := by
  obtain ⟨x,rfl⟩ := wrapEvery a
  obtain ⟨y,rfl⟩ := wrapEvery b
  apply wrapped.mpr
  cases x with
  | mk A f =>
    cases y with
    | mk B g =>
      rw [twin]
      have m (t) := (wrappedEdge t _).symm.trans ((h (wrap t)).trans (wrappedEdge _ _))
      constructor
      · intro i
        exact (m (f i)).mp ⟨i,twinSelf _⟩
      intro j
      obtain ⟨i,q⟩ := (m (g j)).mpr ⟨j,twinSelf _⟩
      exact ⟨i,twinFlip q⟩

def bed (n : Nat) := wrap (stair n)

def inBed (f : Nat → Crown) := ∀ n u, childOf u (f n) ↔ ∃ i, i < n ∧ f i = u

theorem bedOK : inBed bed := by
  intro n u
  obtain ⟨t,rfl⟩ := wrapEvery u
  unfold bed
  rw [wrappedEdge,stair]
  change (∃ j : Fin n, twin t (stair j.val)) ↔ _
  constructor
  · rintro ⟨j,q⟩
    exact ⟨_,j.isLt,(wrapped.mpr q).symm⟩
  rintro ⟨j,h,q⟩
  exact ⟨⟨j,h⟩,wrapped.mp q.symm⟩

theorem onlyBed (f : Nat → Crown) : inBed f ↔ bed = f := by
  constructor
  · intro a
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      apply crownExt
      intro u
      rw [bedOK n u,a n u]
      apply exists_congr
      intro i
      by_cases b : i < n
      · rw [ih i b]
      simp [b]
  rintro rfl
  exact bedOK
end
end Kinetic
namespace Kinetic
open Classical TreeColors
noncomputable section

abbrev SceneC := Nat → Crown

def drawn (s : Scene) : SceneC := fun i => wrap (s i)

def enter (a : Crown) (s : SceneC) : SceneC :=
  fun i => if i = 0 then a else s (i-1)

theorem afterMove (a : Tree) (s : Scene) : enter (wrap a) (drawn s) = drawn (TreeColors.add a s) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [enter,drawn,TreeColors.add]

def agree (k : Nat) (s t : SceneC) :=
  ∀ i, i < k → ∀ j, j < k →
    (s i = s j ↔ t i = t j) ∧ (childOf (s i) (s j) ↔ childOf (t i) (t j))

theorem agreeIff (k) (s t : Scene) :
    agree k (drawn s) (drawn t) ↔ board k s = board k t := by
  unfold agree drawn board
  simp only [wrapped,wrappedEdge]
  constructor
  · intro h
    funext i j
    have q := h i.val i.isLt j.val j.isLt
    exact Prod.ext (propext q.1) (propext q.2)
  intro h i p j q
  have v := congrFun (congrFun h ⟨i,p⟩) ⟨j,q⟩
  exact ⟨Iff.of_eq (congrArg Prod.fst v),Iff.of_eq (congrArg Prod.snd v)⟩

abbrev Position := Nat → SceneC → SceneC → Prop

def roundC (u : Position) (k : Nat) (s t : SceneC) :=
  agree k s t ∧
  (∀ x, ∃ y, u (k+1) (enter x s) (enter y t)) ∧
  (∀ y, ∃ x, u (k+1) (enter x s) (enter y t))

def duel : Nat → Position := count agree (fun _ => roundC)

theorem duelOK (d k) (s t : Scene) :
    duel d k (drawn s) (drawn t) ↔ color d k s = color d k t := by
  induction d generalizing s t k with
  | zero => exact agreeIff k s t
  | succ d ih =>
    change roundC (duel d) k (drawn s) (drawn t) ↔ _
    constructor
    · rintro ⟨p,h,a⟩
      refine Prod.ext ((agreeIff _ _ _).mp p) ?_
      funext c
      apply propext
      change (∃ x, color d (k+1) (TreeColors.add x s) = c) ↔
        (∃ y, color d (k+1) (TreeColors.add y t) = c)
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨y,w⟩ := h (wrap x)
        obtain ⟨b,rfl⟩ := wrapEvery y
        rw [afterMove,afterMove] at w
        exact ⟨b,((ih _ _ _).mp w).symm⟩
      rintro ⟨y,rfl⟩
      obtain ⟨x,w⟩ := a (wrap y)
      obtain ⟨b,rfl⟩ := wrapEvery x
      rw [afterMove,afterMove] at w
      exact ⟨b,(ih _ _ _).mp w⟩
    intro h
    refine ⟨(agreeIff _ _ _).mpr (sameBoard h),?_,?_⟩
    · intro x
      obtain ⟨b,rfl⟩ := wrapEvery x
      obtain ⟨c,w⟩ := reply h b
      exact ⟨wrap c,by rw [afterMove,afterMove];exact (ih _ _ _).mpr w.symm⟩
    intro y
    obtain ⟨b,rfl⟩ := wrapEvery y
    obtain ⟨c,w⟩ := reply h.symm b
    exact ⟨wrap c,by rw [afterMove,afterMove];exact (ih _ _ _).mpr w⟩

def tie (d m n : Nat) := duel d 1 (fun _ => bed m) (fun _ => bed n)

theorem tieOK (d m n) : tie d m n ↔ shade d m = shade d n :=
  duelOK d 1 (fun _ => stair m) (fun _ => stair n)
end
end Kinetic
namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field

local instance posCode : Code Position := inferInstance
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 500

theorem Built.inBed : Built (inBed) (20000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Crown)) (β:=Prop) (Area.nat.arr Area.crown) (Routed.every (α:=Nat) Area.nat
        (Routed.every (α:=Crown) Area.crown ((((Built.child.here _).ap (Routed.var _ Crown)).ap ((((Routed.var _ (Nat
        → Crown)).wk Nat).wk Crown).ap ((Routed.var _ Nat).wk Crown))).iff (Routed.any (α:=Nat) Area.nat
        ((((Built.lt.here _).ap (Routed.var _ Nat)).ap (((Routed.var _ Nat).wk Crown).wk Nat)).and ((((((Routed.var _
        (Nat → Crown)).wk Nat).wk Crown).wk Nat).ap (Routed.var _ Nat)).is ((Routed.var _ Crown).wk Nat))))))))
  decide

theorem Built.bed : Built bed 20008 := Built.solve (α:=Nat → Crown) Built.inBed onlyBed

theorem Built.enter : Built (enter) (6000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Crown) (β:=((Nat → Crown) → (Nat → Crown))) Area.crown (Routed.lam (α:=(Nat → Crown))
        (β:=(Nat → Crown)) (Area.nat.arr Area.crown) (Routed.lam (α:=Nat) (β:=Crown) Area.nat (((Routed.var _ Nat).is
        (Routed.nat 0 _)).ite (((Routed.var _ Crown).wk (Nat → Crown)).wk Nat) (((Routed.var _ (Nat → Crown)).wk
        Nat).ap (((Built.sub.here _).ap (Routed.var _ Nat)).ap (Routed.nat 1 _)))))))
  decide

theorem Built.agree : Built (agree) (26000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Nat) (β:=((Nat → Crown) → ((Nat → Crown) → Prop))) Area.nat (Routed.lam (α:=(Nat → Crown))
        (β:=((Nat → Crown) → Prop)) (Area.nat.arr Area.crown) (Routed.lam (α:=(Nat → Crown)) (β:=Prop) (Area.nat.arr
        Area.crown) (Routed.every (α:=Nat) Area.nat ((((Built.lt.here _).ap (Routed.var _ Nat)).ap ((((Routed.var _
        Nat).wk (Nat → Crown)).wk (Nat → Crown)).wk Nat)).imp (Routed.every (α:=Nat) Area.nat ((((Built.lt.here _).ap
        (Routed.var _ Nat)).ap (((((Routed.var _ Nat).wk (Nat → Crown)).wk (Nat → Crown)).wk Nat).wk Nat)).imp
        ((((((((Routed.var _ (Nat → Crown)).wk (Nat → Crown)).wk Nat).wk Nat).ap ((Routed.var _ Nat).wk Nat)).is
        (((((Routed.var _ (Nat → Crown)).wk (Nat → Crown)).wk Nat).wk Nat).ap (Routed.var _ Nat))).iff
        (((((Routed.var _ (Nat → Crown)).wk Nat).wk Nat).ap ((Routed.var _ Nat).wk Nat)).is ((((Routed.var _ (Nat →
        Crown)).wk Nat).wk Nat).ap (Routed.var _ Nat)))).and ((((Built.child.here _).ap (((((Routed.var _ (Nat →
        Crown)).wk (Nat → Crown)).wk Nat).wk Nat).ap ((Routed.var _ Nat).wk Nat))).ap (((((Routed.var _ (Nat →
        Crown)).wk (Nat → Crown)).wk Nat).wk Nat).ap (Routed.var _ Nat))).iff (((Built.child.here _).ap
        ((((Routed.var _ (Nat → Crown)).wk Nat).wk Nat).ap ((Routed.var _ Nat).wk Nat))).ap ((((Routed.var _ (Nat →
        Crown)).wk Nat).wk Nat).ap (Routed.var _ Nat))))))))))))
  decide

theorem Built.roundC : Built (roundC) (110000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → ((Nat → Crown) → ((Nat → Crown) → Prop)))) (β:=(Nat → ((Nat → Crown) → ((Nat → Crown)
        → Prop)))) (Area.nat.arr ((Area.nat.arr Area.crown).arr ((Area.nat.arr Area.crown).arr Area.prop)))
        (Routed.lam (α:=Nat) (β:=((Nat → Crown) → ((Nat → Crown) → Prop))) Area.nat (Routed.lam (α:=(Nat → Crown))
        (β:=((Nat → Crown) → Prop)) (Area.nat.arr Area.crown) (Routed.lam (α:=(Nat → Crown)) (β:=Prop) (Area.nat.arr
        Area.crown) (((((Built.agree.here _).ap (((Routed.var _ Nat).wk (Nat → Crown)).wk (Nat → Crown))).ap
        ((Routed.var _ (Nat → Crown)).wk (Nat → Crown))).ap (Routed.var _ (Nat → Crown))).and ((Routed.every
        (α:=Crown) Area.crown (Routed.any (α:=Crown) Area.crown (((((((((Routed.var _ (Nat → ((Nat → Crown) → ((Nat →
        Crown) → Prop)))).wk Nat).wk (Nat → Crown)).wk (Nat → Crown)).wk Crown).wk Crown).ap (((Built.add.here _).ap
        (((((Routed.var _ Nat).wk (Nat → Crown)).wk (Nat → Crown)).wk Crown).wk Crown)).ap (Routed.nat 1 _))).ap
        (((Built.enter.here _).ap ((Routed.var _ Crown).wk Crown)).ap ((((Routed.var _ (Nat → Crown)).wk (Nat →
        Crown)).wk Crown).wk Crown))).ap (((Built.enter.here _).ap (Routed.var _ Crown)).ap (((Routed.var _ (Nat →
        Crown)).wk Crown).wk Crown))))).and (Routed.every (α:=Crown) Area.crown (Routed.any (α:=Crown) Area.crown
        (((((((((Routed.var _ (Nat → ((Nat → Crown) → ((Nat → Crown) → Prop)))).wk Nat).wk (Nat → Crown)).wk (Nat →
        Crown)).wk Crown).wk Crown).ap (((Built.add.here _).ap (((((Routed.var _ Nat).wk (Nat → Crown)).wk (Nat →
        Crown)).wk Crown).wk Crown)).ap (Routed.nat 1 _))).ap (((Built.enter.here _).ap (Routed.var _ Crown)).ap
        ((((Routed.var _ (Nat → Crown)).wk (Nat → Crown)).wk Crown).wk Crown))).ap (((Built.enter.here _).ap
        ((Routed.var _ Crown).wk Crown)).ap (((Routed.var _ (Nat → Crown)).wk Crown).wk Crown)))))))))))
  decide

theorem Built.duel : Built (duel) (1000000) := by
  apply Built.grow
  · exact ((((Built.count (Area.nat.arr ((Area.nat.arr Area.crown).arr ((Area.nat.arr Area.crown).arr
        Area.prop)))).here _).ap (Built.agree.here _)).ap (Routed.lam (α:=Nat) (β:=((Nat → ((Nat → Crown) → ((Nat →
        Crown) → Prop))) → (Nat → ((Nat → Crown) → ((Nat → Crown) → Prop))))) Area.nat (Routed.lam (α:=(Nat → ((Nat →
        Crown) → ((Nat → Crown) → Prop)))) (β:=(Nat → ((Nat → Crown) → ((Nat → Crown) → Prop)))) (Area.nat.arr
        ((Area.nat.arr Area.crown).arr ((Area.nat.arr Area.crown).arr Area.prop))) ((Built.roundC.here _).ap
        (Routed.var _ (Nat → ((Nat → Crown) → ((Nat → Crown) → Prop))))))))
  decide

theorem Built.tie : Built (tie) (1100000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Nat) (β:=(Nat → (Nat → Prop))) Area.nat (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat
        (Routed.lam (α:=Nat) (β:=Prop) Area.nat (((((Built.duel.here _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap
        (Routed.nat 1 _)).ap (Routed.lam (α:=Nat) (β:=Crown) Area.nat ((Built.bed.here _).ap (((Routed.var _ Nat).wk
        Nat).wk Nat)))).ap (Routed.lam (α:=Nat) (β:=Crown) Area.nat ((Built.bed.here _).ap ((Routed.var _ Nat).wk
        Nat)))))))
  decide
end
end Kinetic
namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field

theorem Built.fresh : Built (TreeColors.fresh) (1200000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun d n => ∀ i, i < n → ¬ Kinetic.tie d i n)
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat (Routed.lam (α:=Nat) (β:=Prop) Area.nat (Routed.every
          (α:=Nat) Area.nat ((((Built.lt.here _).ap (Routed.var _ Nat)).ap ((Routed.var _ Nat).wk Nat)).imp
          (((((Built.tie.here _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap (Routed.var _ Nat)).ap ((Routed.var _
          Nat).wk Nat)).neg)))))
    · funext d n
      exact propext (by simp only [TreeColors.fresh,tieOK,ne_eq])
  decide

theorem Built.prefixSum : Built (TreeColors.prefixSum) (2600000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun d => Kinetic.count 0 (fun i x => Nat.add x (if TreeColors.fresh d i then 2^i else 0)))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.nat 0 _)).ap
          (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat (((Built.add.here
          _).ap (Routed.var _ Nat)).ap ((((Built.fresh.here _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap
          ((Routed.var _ Nat).wk Nat)).ite (((Built.power.here _).ap (Routed.nat 2 _)).ap ((Routed.var _ Nat).wk
          Nat)) (Routed.nat 0 _)))))))
    · funext d k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Kinetic.count,TreeColors.prefixSum,ih]
        rfl
  decide

def report (d n : Nat) : Prop :=
  ∃ b, (∀ m, ∃ j, j < b ∧ tie d j m) ∧ TreeColors.prefixSum d b = n

theorem reportExact (d n) : report d n ↔ TreeColors.mask d = n := by
  simp only [report,tieOK]
  constructor
  · rintro ⟨b,h,rfl⟩
    exact TreeColors.independent (b:=b) h
  rintro rfl
  exact ⟨_,TreeColors.finalPrefix d,rfl⟩

theorem Built.report : Built (report) (4000000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat (Routed.lam (α:=Nat) (β:=Prop) Area.nat (Routed.any (α:=Nat)
        Area.nat ((Routed.every (α:=Nat) Area.nat (Routed.any (α:=Nat) Area.nat ((((Built.lt.here _).ap (Routed.var _
        Nat)).ap (((Routed.var _ Nat).wk Nat).wk Nat)).and ((((Built.tie.here _).ap (((((Routed.var _ Nat).wk Nat).wk
        Nat).wk Nat).wk Nat)).ap (Routed.var _ Nat)).ap ((Routed.var _ Nat).wk Nat))))).and ((((Built.prefixSum.here
        _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap (Routed.var _ Nat)).is ((Routed.var _ Nat).wk Nat))))))
  decide

theorem Built.mask : Built TreeColors.mask 4000013 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.solve (P:=fun i => Kinetic.report i.2)
    · exact (Built.report.here _).ap (Routed.var _ Nat)
    exact fun _ => reportExact _
  decide

set_option exponentiation.threshold 600 in
theorem Built.colorMask : Built TreeColors.depthMask 4010000 := by
  apply Built.grow
  · exact Built.mask.ap ((Built.power.ap (Routed.nat 2 _)).ap (Routed.nat 512 _))
  decide
end
end Kinetic
namespace Kinetic
noncomputable section

theorem shortRun {z n : Nat} (h : Built z n) (p : n ≤ 2^64) : 2^z < pulse 5 :=
  Nat.lt_of_lt_of_le (Trace.lamp (k:=z) h)
    (later (Nat.le_trans p (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_of_lt energy))))
end
end Kinetic
