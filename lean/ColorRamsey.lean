import ColorMinimal

/-! Infinite Ramsey theorem, with the arity supplied as a parameter.
The construction fuses a sequence of successively thinned infinite sets. -/
namespace TreeColors
open Classical
noncomputable section
namespace Ramsey

def chunk : Nat → Rate → List Nat
  | 0,_ => []
  | k+1,f => f 0 :: chunk k (fun i => f (i+1))

theorem mapChunk (k : Nat) (f g : Rate) :
    (chunk k g).map f = chunk k (f ∘ g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [chunk,List.map_cons,ih,chunk]
    rfl

theorem increasingId : Increases id := fun _ _ h => h

theorem compose {f g} (a : Increases f) (b : Increases g) : Increases (f ∘ g) :=
  fun _ _ h => a (b h)

theorem weak {f} (a : Increases f) {i j} (p : i ≤ j) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le p with e|e
  · rw [e];exact Nat.le_refl _
  exact Nat.le_of_lt (a e)

theorem reflect {f} (a : Increases f) {i j} (p : f i < f j) : i < j :=
  Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt p (weak a h))

theorem infiniteFiber (f : Rate) {d : Nat} (b : ∀ i, f i < d) :
    ∃ p, Increases p ∧ ∃ c, ∀ i, f (p i) = c := by
  have h (k) : ∃ a ∈ List.range d, ∃ n ≥ k, f n = a :=
    ⟨_,List.mem_range.mpr (b k),k,Nat.le_refl _,rfl⟩
  obtain ⟨a,_,u⟩ := selectOften _ (fun a n => f n = a) h
  let p : Rate := Nat.rec (choose (u 0)) (fun _ j => choose (u (j+1)))
  refine ⟨p,increasesOfStep (fun i => (choose_spec (u (p i+1))).1),a,?_⟩
  intro i
  cases i with
  | zero => exact (choose_spec (u 0)).2
  | succ i => exact (choose_spec (u (p i+1))).2

abbrev Paint := List Nat → Nat
abbrev Stream := Subtype Increases

def RamseyAt (k : Nat) := ∀ (d : Nat) (C : Paint), (∀ l, C l < d) →
  ∃ f, Increases f ∧ ∃ c, ∀ g, Increases g → C (chunk k (f ∘ g)) = c

def Thin (k : Nat) (C : Paint) (s t : Stream) :=
  s.val 0 < t.val 0 ∧ (∀ i, ∃ j, s.val j = t.val i) ∧
  ∀ g, Increases g → C (s.val 0 :: chunk k (t.val ∘ g)) =
    C (s.val 0 :: chunk k t.val)

theorem thinExists {k d : Nat} {C : Paint} (r : RamseyAt k) (b : ∀ w, C w < d)
    (s : Stream) : ∃ t, Thin k C s t := by
  let tail := fun i => s.val (i+1)
  have a : Increases tail := fun i j h => s.property (Nat.succ_lt_succ h)
  obtain ⟨f,e,c,h⟩ := r d (fun l => C (s.val 0 :: l.map tail)) (fun _ => b _)
  refine ⟨⟨tail ∘ f,compose a e⟩,s.property (Nat.succ_pos (f 0)),
    fun i => ⟨_,rfl⟩,?_⟩
  intro g p
  have l := h g p
  have u := h id increasingId
  rw [mapChunk] at l u
  exact l.trans u.symm

theorem infinite (k : Nat) : RamseyAt k := by
  induction k with
  | zero =>
    intro _ C _
    exact ⟨id,increasingId,C [],fun _ _ => rfl⟩
  | succ k ih =>
    intro d C b
    let z : Nat → Stream :=
      Nat.rec ⟨id,increasingId⟩ (fun _ s => choose (thinExists ih b s))
    have step (i : Nat) : Thin k C (z i) (z (i+1)) := choose_spec (thinExists ih b (z i))
    let x := fun i => (z i).val 0
    have xi : Increases x := increasesOfStep (fun i => (step i).1)
    have reach (i j) (l : i ≤ j) : ∀ a, ∃ r, (z i).val r = (z j).val a := by
      induction l with
      | refl => exact fun a => ⟨a,rfl⟩
      | @step j _ e =>
        intro a
        obtain ⟨m,h⟩ := (step j).2.1 a
        obtain ⟨r,u⟩ := e m
        exact ⟨r,u.trans h⟩
    let dye := fun i => C (x i :: chunk k (z (i+1)).val)
    have fixColor (g : Rate) (l : Increases g) :
        C (chunk (k+1) (x ∘ g)) = dye (g 0) := by
      let t := z (g 0+1)
      have h (j : Nat) : ∃ r, t.val r = x (g (j+1)) :=
        reach (g 0+1) (g (j+1)) (l (Nat.succ_pos _)) 0
      obtain ⟨e,w⟩ := Classical.axiomOfChoice h
      have inc : Increases e := by
        intro a b u
        apply reflect t.property
        rw [w,w]
        exact xi (l (Nat.succ_lt_succ u))
      have eq : (fun i => (x ∘ g) (i+1)) = t.val ∘ e :=
        funext (fun i => (w i).symm)
      rw [chunk,eq]
      exact (step (g 0)).2.2 e inc
    obtain ⟨f,p,c,e⟩ := infiniteFiber dye (fun i => b _)
    exact ⟨x ∘ f,compose xi p,c,fun g h =>
      (fixColor (f ∘ g) (compose p h)).trans (e _)⟩

end Ramsey

end
end TreeColors
