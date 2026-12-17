import ParityRing
import ParitySpan

/-! A finite spanning family admits only finitely many simultaneous
bit patterns. Every polynomial factors through that finite image. -/

namespace Parity
open Classical
noncomputable section

def finite {A : Type u} (F : A → Prop) := ∃ l : List A, ∀ x, F x → x ∈ l

def ports := List.finRange 17

theorem baseFinite : finite elementary := by
  let p : List Tensor := ports.flatMap fun i => instruments.map (matchSample i)
  let q : List Tensor := ports.flatMap fun i => ports.map (agree i)
  let r : List Tensor := ports.flatMap fun i => ports.flatMap fun j => ports.map (joined i j)
  have all (i : Port) : i ∈ ports := List.mem_finRange _
  refine ⟨p++q++r,?_⟩
  rintro t (⟨a,f,h,rfl⟩|⟨a,b,rfl⟩|⟨a,b,c,rfl⟩)
  · exact List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_flatMap.mpr ⟨_,all a,List.mem_map.mpr ⟨_,h,rfl⟩⟩
  · exact List.mem_append_left _ <| List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨_,all a,List.mem_map.mpr ⟨_,all b,rfl⟩⟩
  exact List.mem_append_right _ <| List.mem_flatMap.mpr ⟨_,all a,
    List.mem_flatMap.mpr ⟨_,all b,List.mem_map.mpr ⟨_,all c,rfl⟩⟩⟩

/-- List every sublist without assuming decidable equality. -/
def samples {A : Type u} : List A → List (List A)
  | [] => [[]]
  | a::l => (samples l).flatMap fun b => [b,a::b]

def retain {A : Type u} (l : List A) (p : A → Prop) := l.filter fun t => decide (p t)

theorem sampled {A : Type u} (l : List A) (p : A → Prop) : retain l p ∈ samples l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons a l ih =>
    rw [samples]
    refine List.mem_flatMap.mpr ⟨_,ih,?_⟩
    by_cases h : p a <;> simp [retain,h]

theorem kept {A : Type u} {l : List A} {p : A → Prop} {x} : x ∈ retain l p ↔ x ∈ l ∧ p x := by
  simp [retain]

def signs (l : List Tensor) (s : Point) := retain l fun f => f s

theorem ring.invariant {l : List Tensor} {F : Family} (h : ∀ g, F g → g ∈ l)
    {p : Tensor} (b : ring F p) {s t} (e : signs l s = signs l t) : p s = p t := by
  induction b with
  | one => rfl
  | @atom g a =>
    have d : g ∈ signs l s ↔ g ∈ signs l t := by rw [e]
    exact propext (by simpa [signs,kept,h g a] using d)
  | add _ _ u v => simp only [u,v]
  | mul _ _ u v => simp only [u,v]

theorem finite.closure {F : Family} (b : finite F) : finite (ring F) := by
  obtain ⟨l,h⟩ := b
  refine ⟨(samples (samples l)).map (fun a s => signs l s ∈ a),?_⟩
  intro p z
  refine List.mem_map.mpr ⟨_,sampled (samples l) (fun a => ∃ t, signs l t = a ∧ p t),?_⟩
  funext s
  apply propext
  rw [kept]
  exact ⟨fun ⟨_,t,e,w⟩ => z.invariant h e ▸ w,fun a => ⟨sampled _ _,s,rfl,a⟩⟩

theorem stages (n : Nat) : finite (pool n) := by
  induction n with
  | zero => exact baseFinite.closure
  | succ n ih =>
    rw [pool.eq_2]
    apply finite.closure
    obtain ⟨l,g⟩ := ih
    refine ⟨(samples ports).flatMap fun a =>
      [false,true].flatMap fun b => l.map (shadow a b),?_⟩
    rintro t ⟨a,b,f,z,rfl⟩
    refine List.mem_flatMap.mpr ⟨_,sampled ports (fun i => i ∈ a),
      List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨_,g _ z,?_⟩⟩⟩
    funext s
    simp [shadow,parallel,kept,ports,List.mem_finRange]

attribute [local irreducible] depth
theorem cutoff : ∃ n, bound bank n := by
  obtain ⟨l,g⟩ := stages depth
  have e (w : List Row) : ∃ n, ∀ f ∈ w, (∃ k, short k f) → short n f := by
    induction w with
    | nil => exact ⟨0,by simp⟩
    | cons f w ih =>
      obtain ⟨n,d⟩ := ih
      by_cases h : ∃ k, short k f
      · obtain ⟨k,v⟩ := h
        refine ⟨k+n,?_⟩
        intro x u t
        rcases List.mem_cons.mp u with rfl|b
        · exact v.up (by omega)
        exact (d _ b t).up (by omega)
      refine ⟨n,?_⟩
      intro x u t
      exact d _ ((List.mem_cons.mp u).resolve_left (by rintro rfl;contradiction)) t
  obtain ⟨n,b⟩ := e (l.map trace)
  refine ⟨n,?_⟩
  rintro _ ⟨f,h,rfl⟩
  exact b _ (List.mem_map.mpr ⟨_,g _ h,rfl⟩)
end
end Parity
