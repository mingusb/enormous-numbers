import ColorLine

/-! Amplify a one-variable invariance property to any number of
independent variables. The palette is allowed to consist of color tables. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

def Lines (a : Nat) (f : Nat → Nat) :=
  ∀ (X : Type) (L : List X), ∃ N, Rule a f X L N

def Flat (a k : Nat) (f : Nat → Nat) (X : Type) (L : List X) (N : Nat) :=
  ∀ C : Word → X, (∀ w, C w ∈ L) →
    ∃ s, Fit a s ∧ s.length = k ∧ width s = N ∧
      ∀ w, Good a w → w.length = k → C (spread s w) = C (spread s (w.map f))

def charts {X : Type} (L : List X) (ws : List Word) := words L ws.length

theorem chart {X : Type} {L : List X} (ws : List Word) (f : Word → X)
    (b : ∀ u, f u ∈ L) : ws.map f ∈ charts L ws :=
  wordsMem (by simp) (by rw [List.forall_mem_map]; exact fun _ _ => b _)

theorem amplify {a f} (h : Lines a f) (preserve : ∀ i, i < a → f i < a) (k : Nat) :
    ∀ (X : Type) (L : List X), ∃ N, Flat a k f X L N := by
  induction k with
  | zero =>
    intro X L
    refine ⟨0,fun C _ => ⟨[],by simp [Fit],rfl,rfl,?_⟩⟩
    intro w _ _
    rfl
  | succ k ih =>
    intro X L
    let V := menu a k
    obtain ⟨j,m⟩ := h _ (charts L V)
    let U := menu a j
    obtain ⟨t,r⟩ := ih _ (charts L U)
    refine ⟨j+t,?_⟩
    intro C b
    obtain ⟨s,u,z,y,q⟩ := r (fun v => U.map (fun p => C (p++v))) (fun _ => chart _ _ (fun _ => b _))
    obtain ⟨l,o,d,w⟩ := m (fun p => V.map (fun v => C (p++spread s v)))
      (fun _ => chart _ _ (fun _ => b _))
    refine ⟨l::s,?_,by simp [z],by rw [widthStep,d,y],?_⟩
    · intro l e
      rcases List.mem_cons.mp e with rfl|i
      · exact o
      exact u l i
    rintro (_|⟨i,v⟩) g e
    · simp at e
    have e' : v.length = k := Nat.succ.inj e
    have gv : Good a v := fun _ x => g _ (List.mem_cons_of_mem _ x)
    have gi := g _ List.mem_cons_self
    have p := List.map_inj_left.mp (q v gv e') (fill l i)
      (has (goodFill o gi) (Nat.le_of_eq ((lengthFill _ _).trans d)))
    have t := List.map_inj_left.mp (w i gi)
    have keep : v.map f ∈ V := by
      apply has _ (by simp [e'])
      intro x m
      obtain ⟨z,y,rfl⟩ := List.mem_map.mp m
      exact preserve _ (gv z y)
    exact p.trans (t _ keep)

def plug (l : Line) (e : Option Nat) :=
  l.map (fun i => i.orElse (fun _ => e))

def build : Frame → Line → Line
  | l::s,e::v => plug l e ++ build s v
  | _,_ => []

theorem buildSpec {a s v} (u : Fit a s) (e : List.length v = s.length)
    (g : ∀ i, some i ∈ v → i < a) :
    (build s v).length = width s ∧ (none ∈ v → none ∈ build s v) ∧
    (∀ i, some i ∈ build s v → i < a) ∧
    ∀ x, fill (build s v) x = spread s (fill v x) := by
  induction s generalizing v with
  | nil => cases v <;> simp [width,build,fill,spread] at *
  | cons l s ih =>
    cases v with
    | nil => simp at e
    | cons c v =>
      obtain ⟨w,n,b,f⟩ := ih (fun _ m => u _ (List.mem_cons_of_mem _ m)) (v:=v)
        (Nat.succ.inj e) (fun _ h => g _ (List.mem_cons_of_mem _ h))
      have ok := u l List.mem_cons_self
      rw [build]
      refine ⟨by rw [List.length_append,w,widthStep]; simp [plug],?_,?_,?_⟩
      · intro h
        rcases List.mem_cons.mp h with rfl|m
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨none,ok.1,rfl⟩)
        exact List.mem_append_right _ (n m)
      · intro i m
        rcases List.mem_append.mp m with t|t
        · obtain ⟨_|j,r,v⟩ := List.mem_map.mp t
          · exact g _ (List.mem_cons.mpr (.inl v.symm))
          exact ok.2 _ ((show some j = some i from v) ▸ r)
        exact b i t
      intro x
      have z : fill (plug l c) x = fill l (c.getD x) := by
        unfold plug fill
        rw [List.map_map]
        apply List.map_congr_left
        rintro (_|_) _
        · rfl
        rfl
      rw [show fill (c::v) x = c.getD x :: fill v x from rfl,spread]
      rw [show fill (plug l c ++ build s v) x = fill (plug l c) x ++ fill (build s v) x from
        List.map_append,z,f]

/-- Hales-Jewett for a finite alphabet. -/
theorem hj (a : Nat) : Lines (a+1) (fun _ => 0) := by
  induction a with
  | zero =>
    intro X L
    refine ⟨1,fun C _ => ⟨[none],by simp [Valid],rfl,?_⟩⟩
    intro i h
    rw [show i=0 by omega]
  | succ a ih =>
    intro X L
    obtain ⟨k,y⟩ := ih X L
    have d : Lines (a+1+1) (freeze (a+1)) := fun A B => ⟨_,pairLine _ A B⟩
    have r (i) (h : i < a+1+1) : freeze (a+1) i < a+1+1 := by
      unfold freeze; split <;> omega
    obtain ⟨N,z⟩ := amplify d r k X L
    refine ⟨N,?_⟩
    intro C b
    obtain ⟨s,g,t,w,f⟩ := z C b
    obtain ⟨v,u,l,p⟩ := y (fun q => C (spread s q)) (fun _ => b _)
    obtain ⟨i,m,j,e⟩ := buildSpec g (v:=v) (l.trans t.symm)
      (fun x h => Nat.lt_succ_of_lt (u.2 x h))
    refine ⟨_,⟨m u.1,j⟩,i.trans w,?_⟩
    intro x h
    rw [e,e]
    by_cases a' : x < a+1
    · exact p x a'
    have xeq : x = a+1 := by omega
    have ok : Valid (a+1+1) v := ⟨u.1,fun q c => Nat.lt_succ_of_lt (u.2 q c)⟩
    have eq : (fill v x).map (freeze (a+1)) = fill v 0 := by
      unfold fill
      rw [List.map_map]
      apply List.map_congr_left
      rintro (_|q) z
      · simp [freeze,xeq]
      have t := u.2 q z
      simp [freeze,show q ≠ a+1 by omega]
    exact (f _ (goodFill ok h) ((lengthFill _ _).trans l)).trans
      (congrArg (fun q => C (spread s q)) eq)

def Box (a : Nat) (s : Frame) (P : Word → Prop) :=
  ∀ w, Good a w → w.length = s.length → P (spread s w)

theorem multidimensional {a} (h : 0 < a) (k : Nat) (X : Type) (L : List X)
    (C : Word → X) (b : ∀ w, C w ∈ L) :
    ∃ s, Fit a s ∧ s.length = k ∧ ∃ c, Box a s (fun w => C w = c) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  obtain ⟨_,t⟩ := amplify (hj a) (fun _ _ => Nat.succ_pos _) k X L
  obtain ⟨s,u,r,_,j⟩ := t C b
  refine ⟨s,u,r,C (spread s (List.replicate k 0)),?_⟩
  intro w e m
  have y : w.map (fun _ => 0) = List.replicate w.length 0 := by
    clear m
    induction w with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.map_cons,List.length_cons,List.replicate_succ,ih (fun _ p => e _ (List.mem_cons_of_mem _ p))]
  have p := j w e (m.trans r)
  rwa [y,m,r] at p

end Alphabet

end
end TreeColors
