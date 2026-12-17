import Init

/-!
# First appearances in a tree game

The vertices are well-founded trees, with arbitrary small branching.
A position consists of a finite tuple of vertices. Its initial color
records which pairs match and which point to one another. A move
prepends any vertex. At each new depth record the set of colors
obtainable after one move, in addition to the initial color.

On the sequence of finite staircases, set bit n exactly when the
staircase at n has a color that has never occurred before.
-/

namespace TreeColors
open Classical
noncomputable section

structure Tree : Type 1 where
  branches : Type
  child : branches → Tree

/-- Order and duplicate branches are invisible to the players. -/
def twin : Tree → Tree → Prop
  | ⟨_,f⟩, ⟨_,g⟩ =>
    (∀ i, ∃ j, twin (f i) (g j)) ∧ (∀ j, ∃ i, twin (f i) (g j))

def edge (a b : Tree) := ∃ j, twin a (b.child j)

def stair (n : Nat) : Tree := ⟨Fin n, fun i => stair i.val⟩
termination_by n
decreasing_by exact i.isLt

abbrev Scene := Nat → Tree

def add (x : Tree) (s : Scene) : Scene
  | 0 => x
  | n+1 => s n

abbrev Board (k : Nat) := Fin k → Fin k → Prop × Prop

def board (k : Nat) (s : Scene) : Board k :=
  fun i j => (twin (s i.val) (s j.val), edge (s i.val) (s j.val))

def Palette : Nat → Nat → Type
  | 0,k => Board k
  | d+1,k => Board k × (Palette d (k+1) → Prop)

def color : (d k : Nat) → Scene → Palette d k
  | 0,k,s => board k s
  | d+1,k,s => (board k s, fun c => ∃ x, color d (k+1) (add x s) = c)

def shade (d n : Nat) : Palette d 1 := color d 1 (fun _ => stair n)

/- Finiteness, proved using only the standard Lean prelude. -/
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

/-- The entry uses a single game, with one round per 512-bit word. -/
def entry : Nat := mask (2^512)

end
end TreeColors
