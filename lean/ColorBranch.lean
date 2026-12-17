import ColorAbsorb

/-! A monochromatic Carlson-Simpson tree with one common left-variable
word per level. All finite choices of letters occur simultaneously. -/
namespace TreeColors
open Classical
noncomputable section
namespace Grove
open Stone Alphabet

def plug (a : Nat) (w : Word) (i : Nat) := w.map (put a i)
def level (a : Nat) (w : Word) (v : Nat → Word) (f : Rate) : Nat → Word
  | 0 => w
  | j+1 => level a w v f j ++ plug a (v j) (f j)

def Tree (a : Nat) (w : Word) (v : Nat → Word) :=
  Good a w ∧ ∀ i, starts a (v i)

def Flat {X : Type} (C : Word → X) (a : Nat) (w : Word) (v : Nat → Word) (c : X) :=
  ∀ j (f : Rate), (∀ i, i < j → f i < a) → C (level a w v f j) = c

theorem meetAll {P : Point} (p : Pure P) {a} (r : Nat → Test)
    (h : ∀ i, i < a → P (r i)) : P (fun w => ∀ i, i < a → r i w) := by
  induction a with
  | zero => exact p.all (by simp)
  | succ a ih =>
    have g := ih (fun i s => h i (by omega))
    apply p.up (p.meet g (h a (by omega)))
    intro w e i s
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ s) with rfl|m
    · exact e.2
    exact e.1 i m

theorem dye {X : Type} {P : Point} (p : Pure P) (C : Word → X) (L : List X)
    (h : ∀ w, C w ∈ L) : ∃ c, P (fun w => C w = c) := by
  suffices ∀ l : List X, P (fun w => C w ∈ l) → ∃ c, P (fun w => C w = c) from
    this L (p.all h)
  intro l
  induction l with
  | nil =>
    intro e
    obtain ⟨_,t⟩ := p.some e
    cases t
  | cons c l ih =>
    intro e
    rcases p.either (fun w => C w = c) with t|t
    · exact ⟨c,t⟩
    exact ih (p.up (p.meet e t) (fun _ u => (List.mem_cons.mp u.1).resolve_left u.2))

def face (a : Nat) (Q : Point) (i : Nat) := fold (List.map (put a i)) Q
def coherent (a : Nat) (P Q : Point) :=
  ∀ i, i < a → prod P (face a Q i) = P ∧ prod (face a Q i) P = face a Q i

def next (a : Nat) (q : Test) (v : Word) : Test :=
  fun z => ∀ i, i < a → q (plug a v i ++ z)
def Ready (a : Nat) (Q : Point) (q : Test) :=
  q [] ∧ ∀ i, i < a → face a Q i q

variable {a : Nat} {P Q : Point}

theorem beginTree (p : support (Good a) P) (e : coherent a P Q) (q : Test) (h : P q) :
    ∃ w, Good a w ∧ Ready a Q (fun z => q (w++z)) := by
  have y (i) (d : i < a) : prod P (face a Q i) q := by rw [(e i d).1];exact h
  obtain ⟨w,g,k,r⟩ := p.1.some (p.1.meet p.2 (p.1.meet h
    (meetAll p.1 (fun i w => face a Q i (fun z => q (w++z))) y)))
  exact ⟨w,g,by simpa using k,r⟩

theorem branch (s : support (starts a) Q) (e : coherent a P Q)
    (q : Test) (b : Ready a Q q) :
    ∃ v, starts a v ∧ Ready a Q (next a q v) := by
  have stay (i j) (x : i < a) (y : j < a) :
      prod (face a Q i) (face a Q j) q := by
    have g : prod (face a Q i) (face a Q j) =
        prod (prod (face a Q i) P) (face a Q j) := by rw [(e i x).2]
    rw [g,assoc,(e j y).1,(e i x).2]
    exact b.2 i x
  let R := fun i v => q (plug a v i) ∧
    ∀ j, j < a → face a Q j (fun z => q (plug a v i ++ z))
  have r (i) (x : i < a) : Q (R i) :=
    s.1.meet (b.2 i x) (meetAll s.1 (fun j v =>
      face a Q j (fun z => q (plug a v i ++ z))) (fun j y => stay i j x y))
  obtain ⟨v,h,t⟩ := s.1.some (s.1.meet s.2 (meetAll s.1 R r))
  refine ⟨v,h,fun i x => ?_,?_⟩
  · simpa using (t i x).1
  intro j y
  exact meetAll (imagePure s.1 (List.map (put a j))) (fun i z =>
    q (plug a v i ++ z)) (fun i x => (t i x).2 _ y)

theorem infinite (a : Nat) {X : Type} (C : Word → X) (L : List X)
    (h : ∀ w, C w ∈ L) : ∃ w v, Tree a w v ∧ ∃ c, Flat C a w v c := by
  obtain ⟨P,Q,p,s,e⟩ := absorb a
  obtain ⟨c,u⟩ := dye p.1 C L h
  obtain ⟨w,g,b⟩ := beginTree p e _ u
  let State := Subtype (Ready a Q)
  let init : State := ⟨fun z => C (w++z) = c,b⟩
  let ask := fun x : State => branch s e x.val x.property
  let take := fun x : State => choose (ask x)
  let run : Nat → State := Nat.rec init (fun _ x =>
    ⟨next a x.val (take x),(choose_spec (ask x)).2⟩)
  let v := fun j => take (run j)
  refine ⟨w,v,⟨g,fun i => (choose_spec (ask (run i))).1⟩,c,?_⟩
  intro j f m
  have loop (k) (t : k ≤ j) : ∀ z, (run k).val z → C (level a w v f k ++ z) = c := by
    induction k with
    | zero => exact fun _ r => r
    | succ k ih =>
      intro z r
      have y : next a (run k).val (v k) z := r
      rw [level,List.append_assoc]
      exact ih (by omega) _ (y (f k) (m k t))
  simpa using loop j (Nat.le_refl _) [] (run j).property.1

theorem leftPad (a : Nat) (u w : Word) (v f) (j) :
    level a (u++w) v f j = u ++ level a w v f j := by
  induction j with
  | zero => rfl
  | succ i ih => rw [level,level,ih,List.append_assoc]

def depth (w : Word) (v : Nat → Word) : Rate := fun i =>
  (level 0 w v (fun _ => 0) i).length

theorem size (w v j) : depth w v (j+1) = depth w v j + (v j).length := by
  simp [depth,level,plug]

theorem lengths (a w v f j) : (level a w v f j).length = depth w v j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [level,List.length_append,ih,size]; exact congrArg _ (List.length_map _)

theorem Tree.inc {w v} (s : Tree a w v) : Increases (depth w v) := by
  apply increasesOfStep
  intro j
  obtain ⟨z,e⟩ := (s.2 j).2
  rw [size,e,List.length_cons]
  omega

theorem sound {w v} (s : Tree a w v) (j) {f : Rate} (h : ∀ i, i < j → f i < a) :
    Good a (level a w v f j) := by
  induction j with
  | zero => exact s.1
  | succ j ih =>
    rw [level]
    apply join (ih (fun i e => h i (by omega)))
    intro i m
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
    have d := (s.2 j).1 x r
    have t := h j (Nat.lt_succ_self _)
    unfold put
    split <;> omega

end Grove

end
end TreeColors
