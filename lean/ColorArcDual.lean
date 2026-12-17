import ColorQueue

namespace TreeColors
open Classical
noncomputable section
namespace Shifts

structure Graph where
  V : Type
  edge : V → V → Prop

def line (G : Graph) : Graph where
  V := {x : G.V × G.V // G.edge x.1 x.2}
  edge x y := x.val.2 = y.val.1

def iterate {A : Type 1} (f : A → A) : Nat → A → A
  | 0 => id
  | k+1 => fun a => iterate f k (f a)
theorem out {A : Type 1} (f : A → A) (k : Nat) (a : A) :
    iterate f (k+1) a = f (iterate f k a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (f a)

def chain (N : Nat) : Graph := ⟨Fin N, fun i j => i.val < j.val⟩
def possible (r m N : Nat) :=
  let G := iterate line r (chain N)
  ∃ f : G.V → Fin m, ∀ x y, G.edge x y → f x ≠ f y
def limit (r m) := peak (possible r m)
def width (n) := limit n (Queue.wait n)
end Shifts

def seventyThirdEntry := Shifts.width seventySecondEntry

namespace Shifts

structure Order where
  X : Type
  le : X → X → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  anti : ∀ {a b}, le a b → le b a → a=b

def discrete (A : Type) : Order := ⟨A,Eq,Eq.refl,Eq.trans,fun h _ => h⟩
def closed (P : Order) (s : P.X → Prop) :=
  ∀ {a b}, P.le a b → s b → s a
def down (P : Order) : Order where
  X := {s // closed P s}
  le U V := ∀ a, U.val a → V.val a
  refl _ _ h := h
  trans h g a u := g a (h a u)
  anti h g := Subtype.ext (funext (fun a => propext ⟨h a,g a⟩))

def works (G : Graph) (P : Order) :=
  ∃ f : G.V → P.X, ∀ x y, G.edge x y → ¬ P.le (f x) (f y)

theorem step (G P) : works (line G) P ↔ works G (down P) := by
  constructor
  · rintro ⟨f,h⟩
    let D (i : G.V) (a : P.X) := ∃ j, ∃ e : G.edge i j, P.le a (f ⟨(i,j),e⟩)
    have c (i) : closed P (D i) := by
      rintro a b s ⟨j,e,g⟩
      exact ⟨j,e,P.trans s g⟩
    refine ⟨fun i => ⟨D i,c i⟩,?_⟩
    intro i j e a
    have b : D j (f ⟨(i,j),e⟩) := a _ ⟨j,e,P.refl _⟩
    obtain ⟨k,u,w⟩ := b
    exact h ⟨(i,j),e⟩ ⟨(j,k),u⟩ rfl w
  rintro ⟨f,h⟩
  have w (x : (line G).V) :
      ∃ a, (f x.val.1).val a ∧ ¬(f x.val.2).val a := by
    apply Classical.byContradiction
    intro g
    exact h _ _ x.property (fun a u => Classical.byContradiction (fun v => g ⟨a,u,v⟩))
  refine ⟨fun x => choose (w x),?_⟩
  intro x y e t
  change x.val.2 = y.val.1 at e
  apply (choose_spec (w x)).2
  have g : ∀ a, (f y.val.1).val a → (f x.val.2).val a := by rw [e];exact fun _ u => u
  exact g _ ((f y.val.1).property t (choose_spec (w y)).1)

theorem reduce (G P r) :
    works (iterate line r G) P ↔ works G (iterate down r P) := by
  induction r generalizing P with
  | zero => rfl
  | succ r ih =>
    rw [out,step,ih,iterate]

def sorted (P : Order) (l : List P.X) :=
  l.Pairwise (fun a b => ¬ P.le a b)

theorem sort (P : Order) (l : List P.X) :
    ∃ r, sorted P r ∧ ∀ a, a ∈ r ↔ a ∈ l := by
  have insert (x : P.X) (s : List P.X) (u : sorted P s) (h : x ∉ s) :
      ∃ r, sorted P r ∧ ∀ a, a ∈ r ↔ a ∈ x::s := by
    induction s with
    | nil => exact ⟨[x],by simp [sorted],fun _ => Iff.rfl⟩
    | cons y s ih =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp u
      by_cases g : P.le y x
      · have z : ¬ P.le x y := fun e => h (List.mem_cons.mpr (.inl (P.anti e g)))
        refine ⟨x::y::s,List.pairwise_cons.mpr ⟨?_,u⟩,fun _ => Iff.rfl⟩
        intro w hw d
        rcases List.mem_cons.mp hw with rfl|v
        · exact z d
        · exact a _ v (P.trans g d)
      obtain ⟨r,m,t⟩ := ih b (fun e => h (List.mem_cons_of_mem _ e))
      refine ⟨y::r,List.pairwise_cons.mpr ⟨?_,m⟩,?_⟩
      · intro w hw
        rcases List.mem_cons.mp ((t w).mp hw) with rfl|v
        · exact g
        · exact a w v
      · intro w
        simp only [List.mem_cons,t]
        exact or_left_comm
  induction l with
  | nil => exact ⟨[],.nil,fun _ => Iff.rfl⟩
  | cons x l ih =>
    obtain ⟨s,u,v⟩ := ih
    by_cases a : x ∈ s
    · refine ⟨s,u,?_⟩
      intro w
      rw [List.mem_cons,← v]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ a) id⟩
    obtain ⟨r,m,t⟩ := insert x s u a
    exact ⟨r,m,fun w => by rw [t,List.mem_cons,List.mem_cons,v]⟩

def masks {A : Type} : List A → List (A → Prop)
  | [] => [fun _ => False]
  | a::l => masks l ++ (masks l).map (fun s b => b = a ∨ s b)

theorem listed {A : Type} (l : List A) (s : A → Prop) (b : ∀ a, s a → a ∈ l) :
    s ∈ masks l := by
  induction l generalizing s with
  | nil =>
    have u : s = fun _ => False := funext (fun a => propext
      ⟨fun h => by have := b a h;simp at this,False.elim⟩)
    rw [u];exact List.mem_cons_self
  | cons a l ih =>
    rw [masks,List.mem_append]
    by_cases v : s a
    · right
      refine List.mem_map.mpr ⟨fun i => i ≠ a ∧ s i,ih _ ?_,?_⟩
      · exact fun i t => (List.mem_cons.mp (b i t.2)).resolve_left t.1
      funext i
      by_cases u : i=a
      · subst i;simp [v]
      simp [u]
    left
    exact ih _ (fun i t => (List.mem_cons.mp (b i t)).resolve_left (fun e => v (e ▸ t)))

theorem unique {P l} (u : sorted P l) : l.Nodup := by
  unfold sorted at u
  exact u.imp (fun {a b} h (e : a = b) => h (by rw [e];exact P.refl b))

def finite (P : Order) := ∃ l : List P.X, Pairs.lists l
theorem lift {P} (p : finite P) : finite (down P) := by
  obtain ⟨l,_,r⟩ := p
  obtain ⟨s,t,h⟩ := sort (discrete (P.X → Prop)) (masks l)
  have z : Pairs.lists s := ⟨unique t,fun a => (h a).mpr (listed l a (fun i _ => r i))⟩
  exact Pairs.restrictList z (closed P)

theorem fit {N} {P : Order} {l : List P.X} (p : Pairs.lists l)
    (h : works (chain N) P) : N ≤ l.length := by
  obtain ⟨f,u⟩ := h
  have a : ∀ (i j : Fin N), f i = f j → i=j := by
    intro i j e
    have x : ¬ i.val < j.val := fun z => u i j z (by rw [e];exact P.refl _)
    have y : ¬ j.val < i.val := fun z => u j i z (by rw [e];exact P.refl _)
    exact Fin.ext (by omega)
  let f1 : Fin N → P.X := f
  have t := Abelian.uniqueMap _ f1 a (List.nodup_finRange N)
  have g := t.length_le_of_subset (l₂:=l) (fun _ _ => p.2 _)
  rw [List.length_map,List.length_finRange] at g
  exact g

theorem place {P : Order} {l : List P.X} (p : Pairs.lists l) :
    works (chain l.length) P := by
  obtain ⟨r,u,t⟩ := sort P l
  have x := (unique u).length_le_of_subset (l₂:=l) (fun a => (t a).mp)
  have y := p.1.length_le_of_subset (l₂:=r) (fun a => (t a).mpr)
  rw [Nat.le_antisymm y x]
  refine ⟨fun i => r[i.val]'i.isLt,?_⟩
  intro i j a
  exact List.pairwise_iff_getElem.mp u _ _ i.isLt j.isLt a

def principal (P : Order) (a : P.X) : (down P).X :=
  ⟨fun i => P.le i a,fun h e => P.trans h e⟩

theorem extra {P : Order} {l : List P.X} (p : Pairs.lists l)
    {r : List (down P).X} (h : Pairs.lists r) : l.length < r.length := by
  let z : (down P).X := ⟨fun _ => False, fun _ w => w⟩
  have u (x y) (e : principal P x = principal P y) : x=y := by
    have f (a) : P.le a x = P.le a y := congrArg (fun b : (down P).X => b.val a) e
    exact P.anti (Eq.mp (f x) (P.refl _)) (Eq.mpr (f y) (P.refl _))
  have g : (z::l.map (principal P)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,Abelian.uniqueMap _ _ u p.1⟩
    intro a
    obtain ⟨i,_,e⟩ := List.mem_map.mp a
    exact Eq.mp (congrArg (fun b : (down P).X => b.val i) e) (P.refl i)
  have w := g.length_le_of_subset (l₂:=r) (fun _ _ => h.2 _)
  rw [List.length_cons,List.length_map] at w
  exact w

def stage (r m) := iterate down r (discrete (Fin m))

theorem existsStage (r m : Nat) :
    ∃ l : List (stage r m).X, Pairs.lists l ∧ m+r ≤ l.length := by
  induction r with
  | zero =>
    exact ⟨List.finRange m,⟨List.nodup_finRange _,List.mem_finRange⟩,by change m ≤ (List.finRange m).length;rw [List.length_finRange];exact Nat.le_refl _⟩
  | succ r ih =>
    obtain ⟨l,p,a⟩ := ih
    obtain ⟨s,u⟩ := lift (P:=stage r m) ⟨l,p⟩
    have b := extra (P:=stage r m) p u
    have e : stage (r+1) m = down (stage r m) := out _ _ _
    rw [e]
    exact ⟨s,u,by omega⟩

theorem sharp {r m} {l : List (stage r m).X} (p : Pairs.lists l) :
    limit r m = l.length := by
  have eq (N) : possible r m N ↔ works (chain N) (stage r m) :=
    reduce _ (discrete (Fin m)) _
  have g := (eq _).mpr (place (P:=stage r m) p)
  have u : ∀ i, possible r m i → i ≤ l.length :=
    fun i z => fit (P:=stage r m) p ((eq i).mp z)
  have d := hasPeak u ⟨_,g⟩
  exact Nat.le_antisymm (u _ d.1) (d.2 _ g)

theorem subsets (m : Nat) {l : List (stage 1 m).X} (p : Pairs.lists l) :
    2^m ≤ l.length := by
  let f : Fin (2^m) → (stage 1 m).X :=
    fun i => ⟨fun j : Fin m => i.val.testBit j.val = true,
      fun {a b} (e : a = b) u => by rw [e];exact u⟩
  have a (i j : Fin (2^m)) (e : f i = f j) : i=j := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases u : t < m
    · have v : (i.val.testBit t = true) = (j.val.testBit t = true) :=
        congrArg (fun s : (stage 1 m).X => s.val ⟨t,u⟩) e
      cases x : i.val.testBit t <;> cases y : j.val.testBit t <;> simp_all
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt u)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt w),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt w)]
  have t := Abelian.uniqueMap _ f a (List.nodup_finRange _)
  have g := t.length_le_of_subset (l₂:=l) (fun _ _ => p.2 _)
  rw [List.length_map,List.length_finRange] at g
  exact g

theorem exponential (r m : Nat) : 2^m+r ≤ limit (r+1) m := by
  induction r with
  | zero =>
    obtain ⟨l,h,_⟩ := existsStage 1 m
    rw [sharp h]
    exact subsets m h
  | succ r ih =>
    obtain ⟨l,h,_⟩ := existsStage (r+1) m
    obtain ⟨s,u⟩ := lift (P:=stage (r+1) m) ⟨l,h⟩
    have t := extra (P:=stage (r+1) m) h u
    have p : limit (r+1+1) m = s.length := by
      have v : ∀ a : List (stage (r+1+1) m).X, Pairs.lists a →
          limit (r+1+1) m = a.length := fun _ q => sharp q
      have e : stage (r+1+1) m = down (stage (r+1) m) := out _ _ _
      rw [e] at v
      exact v s u
    rw [sharp h] at ih
    rw [p]
    omega

theorem lower {n} (h : 256 ≤ n) :
    repeatOp PlotScale.unit (Signals.depth n) n < width n := by
  have w := Queue.lower h
  have b := Nat.lt_two_pow_self (n:=Queue.wait n)
  have d := exponential (n-1) (Queue.wait n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at d
  unfold width
  omega
end Shifts

theorem seventySecondLarge : 256 ≤ seventySecondEntry :=
  Nat.le_trans seventyFirstLarge (Nat.le_of_lt seventySecondWins)

namespace PlotScale
theorem seventyThirdJump :
    repeatOp unit (Signals.depth seventySecondEntry) seventySecondEntry < seventyThirdEntry :=
  Shifts.lower seventySecondLarge
end PlotScale

theorem seventyThirdWins : seventySecondEntry < seventyThirdEntry := by
  have h := seventySecondLarge
  have b : seventySecondEntry ≤ Signals.depth seventySecondEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth seventySecondEntry))
    PlotScale.seventyThirdJump

end
end TreeColors
