import Standalone

/-!
Transfer a finite number of questions about numbers and binary relations
through the game in record 1. Only the board, the moves and the staircase
trees enter this comparison. There is no assumption about a set model.
-/
namespace BoardTransfer
open TreeColors Classical
noncomputable section

variable {x y z u v : Tree} {m n i j : Nat}

theorem edge_congr (h : twin x y) (k : twin u v) : edge x u ↔ edge y v := by
  cases u with
  | mk _ f =>
    cases v with
    | mk _ g =>
      rw [twin] at k
      constructor
      · rintro ⟨a,r⟩
        obtain ⟨b,s⟩ := k.1 a
        exact ⟨b,twinChain (twinFlip h) (twinChain r s)⟩
      · rintro ⟨b,r⟩
        obtain ⟨a,s⟩ := k.2 b
        exact ⟨a,twinChain h (twinChain r (twinFlip s))⟩

theorem ext (h : ∀ z, edge z x ↔ edge z y) : twin x y := by
  cases x with
  | mk _ f =>
    cases y with
    | mk _ g =>
      rw [twin]
      refine ⟨fun a => (h _).mp ⟨a,twinSelf _⟩,fun b => ?_⟩
      obtain ⟨a,r⟩ := (h _).mpr ⟨b,twinSelf _⟩
      exact ⟨a,twinFlip r⟩

theorem stair_unique (h : twin (stair m) (stair n)) : m = n := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    have a : m ≤ n := by
      apply Nat.le_of_not_gt
      intro p
      obtain ⟨i,k,r⟩ := stepDown h (descend (twinSelf _) p)
      exact (Nat.ne_of_lt k) (ih n p r).symm
    apply Nat.le_antisymm a
    apply Nat.le_of_not_gt
    intro p
    obtain ⟨i,k,r⟩ := stepDown (twinFlip h) (descend (twinSelf _) p)
    exact (Nat.ne_of_lt k) (ih i k (twinFlip r))

theorem stairs : edge (stair m) (stair n) ↔ m < n := by
  constructor
  · intro h
    obtain ⟨i,k,r⟩ := stepDown (twinSelf _) h
    exact (stair_unique r).symm ▸ k
  exact descend (twinSelf _)

theorem empty (z : Tree) : ¬ edge z (stair 0) := by
  intro h
  obtain ⟨_,p,_⟩ := stepDown (twinSelf _) h
  exact (Nat.not_lt_zero _) p

theorem succ_mem : edge x (stair (n+1)) ↔ edge x (stair n) ∨ twin x (stair n) := by
  constructor
  · intro h
    obtain ⟨i,p,q⟩ := stepDown (twinSelf _) h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with r|r
    · exact .inr (r ▸ q)
    · exact .inl ((edge_congr q (twinSelf _)).mpr (stairs.mpr r))
  · rintro (p|p)
    · obtain ⟨i,h,q⟩ := stepDown (twinSelf _) p
      exact (edge_congr q (twinSelf _)).mpr (stairs.mpr (Nat.lt_succ_of_lt h))
    · exact (edge_congr p (twinSelf _)).mpr (stairs.mpr (Nat.lt_succ_self _))

structure Frame where
  d : Nat
  k : Nat
  s : Scene
  t : Scene
  matchColor : color d k s = color d k t

namespace Frame
variable {C D E : Frame}

/-- A link records a pair of already played positions, up to tree equality. -/
def Link (C : Frame) (x y : Tree) : Prop :=
  ∃ i : Fin C.k, twin x (C.s i.val) ∧ twin y (C.t i.val)
def Num (C : Frame) (m n : Nat) := C.Link (stair m) (stair n)
def Sub (C D : Frame) : Prop := ∀ ⦃x y⦄, C.Link x y → D.Link x y
def flip (C : Frame) : Frame := ⟨C.d,C.k,C.t,C.s,C.matchColor.symm⟩
theorem Link.rev (l : C.Link x y) : C.flip.Link y x := by
  obtain ⟨i,a,b⟩ := l
  exact ⟨i,b,a⟩
theorem Num.rev (l : C.Num m n) : C.flip.Num n m := Link.rev l
theorem Sub.rev (s : C.Sub D) : C.flip.Sub D.flip := fun _ _ h => (s h.rev).rev
theorem Sub.num (s : C.Sub D) (h : C.Num i j) : D.Num i j := s h
theorem Sub.thenSub (s : C.Sub D) (p : D.Sub E) : C.Sub E := fun _ _ h => p (s h)
theorem refl (C : Frame) : C.Sub C := fun _ _ h => h

theorem Link.left (l : C.Link x y) (a : twin z x) : C.Link z y := by
  obtain ⟨i,h,k⟩ := l
  exact ⟨i,twinChain a h,k⟩

theorem Link.right (l : C.Link x y) (a : twin z y) : C.Link x z :=
  (l.rev.left a).rev

theorem Link.mem (a : C.Link x y) (b : C.Link u v) : edge x u ↔ edge y v := by
  obtain ⟨i,f,g⟩ := a
  obtain ⟨j,h,k⟩ := b
  have w := congrArg Prod.snd (congrFun (congrFun (sameBoard C.matchColor) i) j)
  exact (edge_congr f h).trans ((Iff.of_eq w).trans (edge_congr g k).symm)

theorem Link.same (a : C.Link x y) (b : C.Link u v) : twin x u ↔ twin y v := by
  obtain ⟨i,f,g⟩ := a
  obtain ⟨j,h,k⟩ := b
  have w : twin (C.s i.val) (C.s j.val) ↔ twin (C.t i.val) (C.t j.val) :=
    Iff.of_eq (congrArg Prod.fst (congrFun (congrFun (sameBoard C.matchColor) i) j))
  exact ⟨fun p => twinChain g (twinChain (w.mp (twinChain (twinFlip f)
      (twinChain p h))) (twinFlip k)),
    fun p => twinChain f (twinChain (w.mpr (twinChain (twinFlip g)
      (twinChain p k))) (twinFlip h))⟩

theorem Num.lt (a : C.Num m n) (b : C.Num i j) : m < i ↔ n < j :=
  stairs.symm.trans ((Link.mem a b).trans stairs)

theorem Num.eq (a : C.Num m n) (b : C.Num i j) : m = i ↔ n = j := by
  have p := a.lt b
  have q := b.lt a
  omega

theorem pick (C : Frame) (h : 1 ≤ C.d) (x : Tree) :
    ∃ D y, C.Sub D ∧ D.d + 1 = C.d ∧ D.Link x y := by
  rcases C with ⟨d,k,s,t,e⟩
  cases d with
  | zero => exact False.elim ((Nat.not_succ_le_zero _) h)
  | succ d =>
    obtain ⟨y,r⟩ := reply e x
    refine ⟨⟨d,k+1,add x s,add y t,r.symm⟩,y,?_,rfl,⟨⟨0,Nat.zero_lt_succ _⟩,
       twinSelf x,twinSelf y⟩⟩
    rintro u v ⟨i,a,b⟩
    exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,a,b⟩

theorem ask (C : Frame) (h : 1 ≤ C.d) (y : Tree) :
    ∃ D x, C.Sub D ∧ D.d + 1 = C.d ∧ D.Link x y := by
  obtain ⟨D,x,s,d,q⟩ := C.flip.pick h y
  exact ⟨D.flip,x,s.rev,d,q.rev⟩

theorem zero (l : C.Link x (stair 0)) (h : 1 ≤ C.d) : twin x (stair 0) := by
  apply ext
  intro z
  obtain ⟨D,y,s,_,a⟩ := C.pick h z
  exact ⟨fun p => False.elim (empty y ((a.mem (s l)).mp p)),
         fun p => False.elim (empty _ p)⟩

theorem next (l : C.Num m n) (a : C.Link x (stair (n+1))) (h : 1 ≤ C.d) :
    twin x (stair (m+1)) := by
  apply ext
  intro z
  obtain ⟨D,y,s,_,b⟩ := C.pick h z
  rw [b.mem (s a),succ_mem,succ_mem,b.mem (s l),b.same (s l)]

def naturals : Tree := ⟨Nat,stair⟩

/-- A reply to the set of all natural numbers must contain every natural.
Only this inclusion is needed to force replies to numbers to be numbers. -/
theorem closed (l : C.Link x naturals) (h : 3 ≤ C.d) (n : Nat) :
    edge (stair n) x := by
  induction n with
  | zero =>
    obtain ⟨D,y,s,d,a⟩ := C.ask (by omega) (stair 0)
    have t := zero a (by omega)
    exact ((a.left (twinFlip t)).mem (s l)).mpr ⟨(0:Nat),twinSelf _⟩
  | succ n ih =>
    obtain ⟨D,y,s,d,a⟩ := C.pick (by omega) (stair n)
    obtain ⟨i,r⟩ := (a.mem (s l)).mp ih
    change Nat at i
    have w : D.Num n i := a.right (twinFlip r)
    obtain ⟨E,z,p,e,b⟩ := D.ask (by omega) (stair (i+1))
    have t := next (p.num w) b (by omega)
    exact ((b.left (twinFlip t)).mem (p (s l))).mpr ⟨i+1,twinSelf _⟩

theorem number (l : C.Link (stair n) x) (h : 4 ≤ C.d) : ∃ m, C.Num n m := by
  obtain ⟨D,y,s,d,a⟩ := C.ask (by omega) naturals
  obtain ⟨m,t⟩ := ((s l).mem a).mp (closed a (by omega) n)
  exact ⟨m,l.right (twinFlip t)⟩

theorem chooseL (C : Frame) (h : 5 ≤ C.d) (n : Nat) :
    ∃ D m, C.Sub D ∧ D.d + 1 = C.d ∧ D.Num n m := by
  obtain ⟨D,x,s,d,a⟩ := C.pick (by omega) (stair n)
  obtain ⟨m,b⟩ := number a (by omega)
  exact ⟨D,m,s,d,b⟩

theorem chooseR (C : Frame) (h : 5 ≤ C.d) (m : Nat) :
    ∃ D n, C.Sub D ∧ D.d + 1 = C.d ∧ D.Num n m := by
  obtain ⟨D,n,s,d,q⟩ := C.flip.chooseL h m
  exact ⟨D.flip,n,s.rev,d,q.rev⟩

theorem playZero (C : Frame) (h : 2 ≤ C.d) :
    ∃ D, C.Sub D ∧ D.d + 1 = C.d ∧ D.Num 0 0 := by
  obtain ⟨D,x,s,d,a⟩ := C.ask (by omega) (stair 0)
  exact ⟨D,s,d,a.left (twinFlip (zero a (by omega)))⟩

theorem Num.succ (l : C.Num m n) (h : 2 ≤ C.d) :
    ∃ D, C.Sub D ∧ D.d + 1 = C.d ∧ D.Num (m+1) (n+1) := by
  obtain ⟨D,x,s,d,a⟩ := C.ask (by omega) (stair (n+1))
  exact ⟨D,s,d,a.left (twinFlip (next (s.num l) a (by omega)))⟩

theorem fixed (C : Frame) (n : Nat) (h : n+2 ≤ C.d) :
    ∃ D, C.Sub D ∧ D.d + (n+1) = C.d ∧ D.Num n n := by
  induction n with
  | zero => exact C.playZero h
  | succ n ih =>
    obtain ⟨D,s,d,a⟩ := ih (by omega)
    obtain ⟨E,p,e,b⟩ := a.succ (by omega)
    exact ⟨E,s.thenSub p,by omega,b⟩


/-- Unordered pairs and Kuratowski ordered pairs of trees. -/
def duo (x y : Tree) : Tree := ⟨Bool,fun b => if b then x else y⟩

theorem duo_mem : edge z (duo x y) ↔ twin z x ∨ twin z y := by
  constructor
  · rintro ⟨b,h⟩
    change Bool at b
    cases b with
    | true => exact .inl h
    | false => exact .inr h
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩

theorem playPair (a : C.Link x y) (b : C.Link u v) (h : 2 ≤ C.d) :
    ∃ D, C.Sub D ∧ D.d + 1 = C.d ∧ D.Link (duo x u) (duo y v) := by
  obtain ⟨D,w,s,d,l⟩ := C.ask (by omega) (duo y v)
  refine ⟨D,s,d,l.left ?_⟩
  apply ext
  intro z
  obtain ⟨E,t,p,_,q⟩ := D.pick (by omega) z
  rw [q.mem (p l), duo_mem,duo_mem,q.same (p (s a)),q.same (p (s b))]

def key (i j : Nat) := duo (duo (stair i) (stair i)) (duo (stair i) (stair j))

theorem keys (a : C.Num m n) (b : C.Num i j) (h : 4 ≤ C.d) :
    ∃ D, C.Sub D ∧ D.Link (key m i) (key n j) := by
  obtain ⟨D,s,d,l⟩ := playPair a a (by omega)
  obtain ⟨E,p,e,r⟩ := playPair (s a) (s b) (by omega)
  obtain ⟨F,q,_,w⟩ := playPair (p l) r (by omega)
  exact ⟨F,(s.thenSub p).thenSub q,w⟩

theorem proj (h : twin (key m i) (key n j)) : m = n ∧ (i = m ∨ i = j) := by
  have k := fun z => edge_congr (twinSelf z) h
  have l (a : Nat) (p : edge (duo (stair m) (stair a)) (key m i)) :
      n = m ∨ n = a := by
    have q : edge (stair n) (duo (stair m) (stair a)) := by
      rcases duo_mem.mp ((k _).mp p) with u|u <;>
        exact (edge_congr (twinSelf _) u).mpr (duo_mem.mpr (.inl (twinSelf _)))
    exact (duo_mem.mp q).imp stair_unique stair_unique
  have e : m = n :=
    ((l m (duo_mem.mpr (.inl (twinSelf _)))).elim id id).symm
  have p := (k _).mp (duo_mem.mpr (.inr (twinSelf _)) :
    edge (duo (stair m) (stair i)) (key m i))
  have t : edge (stair i) (duo (stair m) (stair i)) :=
    duo_mem.mpr (.inr (twinSelf _))
  subst n
  refine ⟨rfl,?_⟩
  rcases duo_mem.mp p with u|u
  · have r := duo_mem.mp ((edge_congr (twinSelf _) u).mp t)
    exact .inl (stair_unique (r.elim id id))
  · exact (duo_mem.mp ((edge_congr (twinSelf _) u).mp t)).imp stair_unique stair_unique

theorem key_unique (h : twin (key m i) (key n j)) : m = n ∧ i = j := by
  have a := proj h
  have b := proj (twinFlip h)
  omega

abbrev Pred := Nat → Nat → Prop
def draws (P : Pred) : Tree :=
  ⟨{p : Nat × Nat // P p.1 p.2},fun p => key p.val.1 p.val.2⟩
def reads (x : Tree) (i j : Nat) := edge (key i j) x

theorem draws_exact {P : Pred} : reads (draws P) i j ↔ P i j := by
  constructor
  · rintro ⟨⟨⟨u,v⟩,w⟩,h⟩
    obtain ⟨rfl,rfl⟩ := key_unique (m:=i) (i:=j) (n:=u) (j:=v) h
    exact w
  · intro h
    exact ⟨⟨(i,j),h⟩,twinSelf _⟩

def Pairing (C : Frame) (P Q : Pred) :=
  ∀ ⦃D : Frame⦄, C.Sub D → 4 ≤ D.d → ∀ ⦃a b i j⦄,
    D.Num a b → D.Num i j → (P a i ↔ Q b j)

theorem Pairing.up {P Q} (l : C.Pairing P Q) (s : C.Sub D) : D.Pairing P Q :=
  fun _ p => l (s.thenSub p)

theorem Pairing.rev {P Q} (l : C.Pairing P Q) : C.flip.Pairing Q P :=
  fun _ p d _ _ _ _ a b => (l p.rev d a.rev b.rev).symm

theorem draw (C : Frame) (h : 1 ≤ C.d) (P : Pred) :
    ∃ D Q, C.Sub D ∧ D.d + 1 = C.d ∧ D.Pairing P Q := by
  obtain ⟨D,x,s,d,w⟩ := C.pick h (draws P)
  refine ⟨D,reads x,s,d,?_⟩
  intro E p e a b i j l r
  obtain ⟨F,q,k⟩ := keys l r e
  exact draws_exact.symm.trans (k.mem (q (p w)))


def graph (f : Nat → Nat) : Pred := fun i j => f i = j
def Fn (C : Frame) (f g : Nat → Nat) := C.Pairing (graph f) (graph g)

theorem Fn.up {f g} (l : C.Fn f g) (s : C.Sub D) : D.Fn f g := Pairing.up l s
theorem Fn.rev {f g} (l : C.Fn f g) : C.flip.Fn g f := Pairing.rev l

theorem mapFn (C : Frame) (h : 8 ≤ C.d) (f : Nat → Nat) :
    ∃ D g, C.Sub D ∧ D.d + 1 = C.d ∧ D.Fn f g := by
  obtain ⟨D,Q,s,d,w⟩ := C.draw (by omega) (graph f)
  have det (b : Nat) : ∃ c, ∀ z, Q b z ↔ c = z := by
    obtain ⟨E,a,p,e,x⟩ := D.chooseR (by omega) b
    obtain ⟨F,c,r,g,y⟩ := E.chooseL (by omega) (f a)
    refine ⟨c,fun z => ?_⟩
    obtain ⟨G,t,q,k,v⟩ := F.chooseR (by omega) z
    have u := w ((p.thenSub r).thenSub q) (by omega) (q.num (r.num x)) v
    exact u.symm.trans ((q.num y).eq v)
  let g b := choose (det b)
  refine ⟨D,g,s,d,?_⟩
  intro E p e a b i j l r
  exact (w p e l r).trans (choose_spec (det b) j)

theorem Fn.value {f g} (l : C.Fn f g) (a : C.Num m n) (d : 5 ≤ C.d) :
    ∃ D, C.Sub D ∧ D.d + 1 = C.d ∧ D.Num (f m) (g n) := by
  obtain ⟨D,x,s,e,p⟩ := C.chooseL d (f m)
  have w : g n = x := (l s (by omega) (s.num a) p).mp rfl
  exact ⟨D,s,e,w.symm ▸ p⟩

/-- The starting coordinate is already on the board. -/
theorem start {k : Nat} (h : shade k m = shade k n) :
    ∃ C : Frame, C.d = k ∧ C.Num m n :=
  ⟨⟨k,1,fun _ => stair m,fun _ => stair n,h⟩,rfl,
    ⟨⟨0,Nat.zero_lt_succ 0⟩,twinSelf _,twinSelf _⟩⟩

/-- A function whose graph is preserved in a game with r moves left. -/
def Stable (r : Nat) (f : Nat → Nat) :=
  ∀ ⦃C : Frame⦄, r ≤ C.d → ∀ ⦃m n i j⦄, C.Num m n → C.Num i j →
      (f m = i ↔ f n = j)

theorem Stable.value {r f} (h : Stable r f) (a : C.Num m n)
    (d : r + 5 ≤ C.d) :
    ∃ D, C.Sub D ∧ D.d + 1 = C.d ∧ D.Num (f m) (f n) := by
  obtain ⟨D,y,s,e,p⟩ := C.chooseL (by omega) (f m)
  have w : f n = y := (h (by omega) (s.num a) p).mp rfl
  exact ⟨D,s,e,w.symm ▸ p⟩

theorem Stable.comp {r t f g} (h : Stable r f) (p : Stable t g) :
    Stable (max r t + 5) (fun x => g (f x)) := by
  intro C d a b x y m n
  obtain ⟨D,s,e,l⟩ := h.value m (by omega)
  exact p (by omega) l (s.num n)

/-- Arbitrarily long iteration costs a bounded number of extra moves.
One paired function graph pins down the entire orbit, by induction. -/
theorem Stable.iter {r f} (h : Stable r f) (p : C.Num m n)
    (d : r + 16 ≤ C.d) :
    ∃ D g, C.Sub D ∧ D.d + 1 = C.d ∧
      D.Fn (fun t => repeatOp f t m) g ∧ ∀ t, g t = repeatOp f t n := by
  obtain ⟨D,g,s,e,q⟩ := C.mapFn (by omega) (fun t => repeatOp f t m)
  refine ⟨D,g,s,e,q,?_⟩
  intro t
  induction t with
  | zero =>
    obtain ⟨E,u,k,z⟩ := D.playZero (by omega)
    exact (q u (by omega) z (u.num (s.num p))).mp rfl
  | succ t ih =>
    obtain ⟨E,a,u,k,w⟩ := D.chooseR (by omega) t
    obtain ⟨F,v,b,z⟩ := w.succ (by omega)
    obtain ⟨G,j,c,x⟩ := ((q.up u).up v).value (v.num w) (by omega)
    obtain ⟨H,l,i,y⟩ := (((q.up u).up v).up j).value (j.num z) (by omega)
    have t' := (h (by omega) (l.num x) y).mp rfl
    rw [repeatOp,← ih]
    exact t'.symm

theorem Stable.repeat {r t f g} (h : Stable r f) (p : Stable t g) :
    Stable (max r t + 24) (fun x => repeatOp f (g x) x) := by
  intro C d m n i j a b
  obtain ⟨D,s,e,c⟩ := p.value a (by omega)
  obtain ⟨E,q,u,k,l,v⟩ := h.iter (s.num a) (by omega)
  have o : repeatOp f (g m) m = i ↔ q (g n) = j :=
    l E.refl (by omega) (u.num c) (u.num (s.num b))
  rw [v] at o
  exact o

end Frame
end
end BoardTransfer
