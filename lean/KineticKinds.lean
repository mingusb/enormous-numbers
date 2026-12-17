import KineticScript

/-! A comparison with the upward type hierarchy. Interpret the entire hierarchy
in one carrier. The equations pin down observations of the represented programs
even for models with superfluous values. -/
namespace TreeColors.Bracket
open TypesUp
noncomputable section

def presents (A : Type) (F : Nat → Operator) :=
  ∃ (E : Rate → A) (D : A → Rate) (ap : Nat → A → A → A)
    (bind : Nat → (A → A) → A) (norm : Nat → A → A)
    (un : Nat → (Nat → A) → A) (start : Nat → A) (dn : Nat → A → Operator),
    (∀ x, D (E x) = x) ∧
    (∀ x, D (norm 0 x) = D x) ∧
    (∀ k f x, ap k (norm (k+1) f) x = ap k f x) ∧
    (∀ k f x, ap k (bind k f) x = norm k (f (norm k x))) ∧
    (∀ g, un 0 g = E (Relative.cap (fun i => D (g i)))) ∧
    (∀ k g, un (k+1) g = bind k (fun x => un k (fun i => ap k (g i) x))) ∧
    start 0 = bind 1 (fun h => bind 0 (fun x =>
       E (Scripts.book (fun r => D (ap 0 h (E r))) (D x)))) ∧
    (∀ k, start (k+1) = bind (k+2) (fun h => bind (k+1) (fun x =>
       un (k+1) (fun i => repeatOp (ap (k+1) h) i x)))) ∧
    (∀ h r, dn 0 h r = D (ap 0 (ap 1 h (bind 0 (fun x => E (Relative.full (D x))))) (E r))) ∧
    (∀ k h, dn (k+1) h = dn k (ap (k+2) h (start k))) ∧
    (∀ k, F k = dn k (start k))

def matchAt {A : Type} (D : A → Rate) (ap : Nat → A → A → A) :
    (k : Nat) → A → TypesUp.Level k → Prop
  | 0 => fun y t => D y = t
  | k+1 => fun y t => ∀ x z, matchAt D ap k x z → matchAt D ap k (ap k y x) (t z)

set_option maxHeartbeats 1200000
theorem faithful {A F} (p : presents A F) : F = TypesUp.stage := by
  obtain ⟨E,D,ap,bd,norm,un,st,dn,de,dn0,an,ab,u0,us,s0,ss,b0,bs,spec⟩ := p
  let R := matchAt D ap
  have push {k} {x : A} {t : TypesUp.Level k} (r : R k x t) : R k (norm k x) t := by
    cases k with
    | zero => exact (dn0 _).trans r
    | succ k =>
      intro a b h
      rw [an]
      exact r a b h
  have liftMap {k} (g : A → A) (v : TypesUp.Level (k+1))
      (w : ∀ x z, R k x z → R k (g x) (v z)) : R (k+1) (bd k g) v := by
    intro x z r
    rw [ab]
    exact push (w _ _ (push r))
  have combine (k) (g : Nat → A) (v : Nat → TypesUp.Level k)
      (w : ∀ i, R k (g i) (v i)) : R k (un k g) (unite k v) := by
    induction k generalizing g with
    | zero =>
      rw [u0]
      exact (de _).trans (congrArg Relative.cap (funext w))
    | succ k ih =>
      rw [us]
      apply liftMap
      intro x z r
      exact ih _ (fun i => v i z) (fun i => w i x z r)
  have first (k) : R (k+2) (st k) (seed k) := by
    cases k with
    | zero =>
      rw [s0]
      apply liftMap
      intro h H q
      apply liftMap
      intro y t e
      have d : D y = t := e
      have b : (fun r => D (ap 0 h (E r))) = H := funext fun r => q (E r) r (de r)
      rw [d,b]
      exact de _
    | succ k =>
      rw [ss]
      apply liftMap
      intro h H q
      apply liftMap
      intro x z r
      apply combine (k+1) _ (fun i => repeatOp H i z)
      intro i
      induction i with
      | zero => exact r
      | succ i ih => exact q _ _ ih
  have last (k) (h : A) (H : TypesUp.Level (k+2)) (w : R (k+2) h H) : dn k h = lower k H := by
    induction k generalizing h with
    | zero =>
      have l : R 1 (bd 0 fun x => E (Relative.full (D x))) Relative.full := by
        apply liftMap
        intro x z r
        rw [show D x = z from r]
        exact de _
      funext r
      rw [b0]
      exact w _ _ l (E r) r (de r)
    | succ k ih =>
      rw [bs]
      exact ih _ _ (w _ _ (first k))
  funext k
  exact (spec k).trans (last k _ _ (first k))

abbrev Shelf := ∀ k, TypesUp.Level k
def initial : Shelf
  | 0 => fun _ => 0
  | _+1 => id

def put (k : Nat) (v : TypesUp.Level k) : Shelf :=
  fun j => if q : k = j then q ▸ v else initial j

theorem atPut (k) (v : TypesUp.Level k) : put k v k = v := by simp [put]

def useAt (k : Nat) (h x : Shelf) : Shelf := put k (h (k+1) (x k))
def build (k : Nat) (f : Shelf → Shelf) : Shelf := put (k+1) (fun x => f (put k x) k)
def normal (k : Nat) (x : Shelf) := put k (x k)

def merged : Nat → (Nat → Shelf) → Shelf
  | 0 => fun g => put 0 (Relative.cap (fun i => g i 0))
  | k+1 => fun g => build k (fun x => merged k (fun i => useAt k (g i) x))
def begun : Nat → Shelf
  | 0 => build 1 (fun h => build 0 (fun x =>
       put 0 (Scripts.book (fun r => useAt 0 h (put 0 r) 0) (x 0))))
  | k+1 => build (k+2) (fun h => build (k+1) (fun x =>
       merged (k+1) (fun i => repeatOp (useAt (k+1) h) i x)))
def ending : Nat → Shelf → Operator
  | 0 => fun h r => useAt 0 (useAt 1 h (build 0 (fun x => put 0 (Relative.full (x 0))))) (put 0 r) 0
  | k+1 => fun h => ending k (useAt (k+2) h (begun k))

theorem realized : ∃ F, presents Shelf F := by
  refine ⟨fun k => ending k (begun k),put 0,(fun x => x 0),useAt,build,normal,
    merged,begun,ending,atPut 0,fun _ => atPut _ _,?_,?_,fun _ => rfl,fun _ _ => rfl,
    rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  · intro k f x
    simp only [useAt,normal,atPut]
  intro k f x
  exact congrArg (fun z : TypesUp.Level (k+1) => put k (z (x k)))
    (atPut (k+1) (fun y => f (put k y) k))

theorem characterizes (F : Nat → Operator) :
    (∃ A : Type, presents A F) ↔ TypesUp.stage = F := by
  constructor
  · rintro ⟨A,p⟩
    exact (faithful p).symm
  rintro rfl
  obtain ⟨G,h⟩ := realized
  exact ⟨Shelf,(faithful h) ▸ h⟩

end
end TreeColors.Bracket
