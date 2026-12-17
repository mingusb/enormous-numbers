import ColorCoordinates

namespace TreeColors
open Classical
noncomputable section
namespace KeySet
open Ramsey

/-- Rename colours by the least code of any word of that colour.
Each entry of the resulting table has its own finite bound. -/
def serial : List Nat → Nat
  | [] => 0
  | a::w => (a + serial w)^2 + a + 1

theorem intervals {a b c d : Nat} (h : a+b < c+d) :
    (a+b)^2+a+1 < (c+d)^2+c+1 := by
  have l := Nat.mul_le_mul h h
  rw [Nat.succ_mul,Nat.mul_succ] at l
  rw [Nat.pow_two,Nat.pow_two];omega

theorem serialUnique {x y} (h : serial x = serial y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [serial] at *
  | cons a x ih =>
    cases y with
    | nil => simp [serial] at h
    | cons b y =>
      rw [serial,serial] at h
      have e : a+serial x = b+serial y := by
        rcases Nat.lt_trichotomy (a+serial x) (b+serial y) with z|z|z
        · exact False.elim (Nat.ne_of_lt (intervals z) h)
        · exact z
        exact False.elim (Nat.ne_of_lt (intervals z) h.symm)
      rw [e] at h
      have f : a = b := by omega
      rw [f,ih (by omega : serial x = serial y)]

def rename (C : Paint) : Paint :=
  fun w => minimum (fun k => ∃ v, serial v = k ∧ C v = C w)

theorem tag (C : Paint) (w : List Nat) :
    (∃ v, serial v = rename C w ∧ C v = C w) ∧ rename C w ≤ serial w := by
  have s := minimumSpec (P:=fun k => ∃ v, serial v = k ∧ C v = C w) ⟨_,w,rfl,rfl⟩
  exact ⟨s.1,s.2 _ ⟨w,rfl,rfl⟩⟩

theorem renamed {C : Paint} {u v} : rename C u = rename C v ↔ C u = C v := by
  constructor
  · intro h
    obtain ⟨x,b,r⟩ := (tag C u).1
    obtain ⟨y,c,q⟩ := (tag C v).1
    have w := serialUnique (b.trans (h.trans c.symm))
    rw [← r,w,q]
  intro h; unfold rename;rw [h]

theorem finiteMenu (l : List (List Nat)) :
    ∃ L : List Paint, ∀ C, clip l (rename C) ∈ L := by
  obtain ⟨v,e⟩ := Machine.boundOn l (fun x k => serial x = k)
    (fun _ _ _ a h => a.symm.trans h)
  obtain ⟨L,h⟩ := tables l (v+1)
  refine ⟨L,fun C => ?_⟩
  let F := clip l (rename C)
  have t : clip l F = F := by
    funext w
    by_cases b : w ∈ l <;> simp [F,clip,b]
  have a : ∀ w, F w < v+1 := by
    intro w
    unfold F clip
    split
    · exact Nat.lt_succ_of_le (Nat.le_trans (tag _ _).2 (e _ (by assumption) _ rfl))
    exact Nat.succ_pos _
  have w := h _ a
  rw [t] at w
  exact w

def Prefix (n r N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, X i = clip (tuples r i) (rename C)) ∧
    ¬ Found n r N (observe r X)

theorem menus {r} (p : 0 < r) (n : Nat) : Menus (Prefix n r) := by
  constructor
  · intro k m x y le e t
    constructor
    · intro i l
      rw [← e i l]
      exact t.1 i (by omega)
    rintro ⟨f,a,l,I,g⟩
    apply t.2
    refine ⟨f,a,Nat.lt_of_lt_of_le l le,I,?_⟩
    have same (w) (b : w (r-1) < demand n r f) :
        Label r (observe r x) (f ∘ w) = Label r (observe r y) (f ∘ w) := by
      unfold Label observe
      rw [endChunk p]
      have u : (f ∘ w) (r-1) < k := Nat.lt_of_le_of_lt (weak a (by omega)) l
      rw [e _ u]
    intro u v s h b c
    unfold Rule
    rw [same u b,same v c]
    exact g u v s h b c
  intro i
  obtain ⟨L,b⟩ := finiteMenu (tuples r i)
  refine ⟨L,?_⟩
  intro m x l t
  obtain ⟨C,w⟩ := t.1 _ l
  rw [w];exact b C

theorem project {r n N : Nat} (p : 0 < r) (t : Counter n r N) :
    ∃ X, Prefix n r N X := by
  obtain ⟨C,b⟩ := t
  let X := fun i => clip (tuples r i) (rename C)
  refine ⟨X,fun _ _ => ⟨C,rfl⟩,?_⟩
  rintro ⟨f,a,l,I,g⟩
  apply b
  refine ⟨f,a,l,I,?_⟩
  have same (w) (h : Increases w) :
      Label r (observe r X) w = rename C (chunk r w) := by
    have v : chunk r w ∈ tuples r (w (r-1)) :=
      wordsMem (Nat.le_of_eq (lengthChunk _ _)) (fun _ e => List.mem_range.mpr
        (Nat.lt_succ_of_le (leChunk h _ e)))
    unfold Label observe X
    rw [endChunk p]
    exact ite_eq_left v
  intro u v s t d e
  have q := g u v s t d e
  unfold Rule at q
  rw [same _ (compose a s),same _ (compose a t),renamed] at q
  exact q

theorem exactRun {n r} (p : 0 < r) : Peak (Counter n r) (run n r) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n r N := by
    intro u
    have many (j) : ∃ m ≥ j, ∃ X, Prefix n r m X := by
      obtain ⟨m,e,q⟩ := u j
      exact ⟨m,e,project p q⟩
    obtain ⟨X,q⟩ := compactPlay (menus p n) many
    obtain ⟨f,a,I,h⟩ := erdosRado r (observe r X)
    exact (q (f (demand n r f-1)+1)).2 ⟨f,a,Nat.lt_succ_self _,I,
      fun x y l b _ _ => h x y l b⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun ⟨_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

end KeySet

end
end TreeColors
