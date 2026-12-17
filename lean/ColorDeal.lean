import ColorStackTower

namespace TreeColors
open Classical
noncomputable section
namespace Stacks
open Stone Alphabet

def slide (k j : Nat) (w : Word) :=
  if j = 0 then [] else repeatOp fall (k-j) w

theorem slides {k j} (a : j ≤ k) : fold (slide k j) (U k) = U j := by
  by_cases b : j = 0
  · subst j
    funext p
    change U k (p ∘ slide k 0) = p []
    apply propext
    constructor
    · intro h
      obtain ⟨_,e⟩ := (stays k).1.some h
      exact e
    exact fun q => (stays k).1.all (fun _ => q)
  induction a with
  | refl =>
    have e : slide j j = id := by
      funext w; rw [slide,ite_eq_right b,Nat.sub_self];rfl
    rw [e];rfl
  | @step k t ih =>
    have h : slide (k+1) j = slide k j ∘ fall := by
      funext w
      have v : j ≤ k := t
      have l : (k+1)-j = (k-j)+1 := by omega
      simp only [slide,ite_eq_right b,Function.comp_apply,l]
      exact Vectors.turn ..
    rw [h]
    change fold (slide k j) (fold fall (U (k+1))) = U j
    rw [step,ih]

abbrev Card := Nat × Word

def deal (k : Nat) (w : Word) (D : List Card) :=
  D.flatMap fun a => (List.range (k+1)).map fun j =>
    (max a.1 j, a.2 ++ slide k j w)

def hand (k : Nat) (x : Nat → Word) : Nat → List Card
  | 0 => [(0,[])]
  | m+1 => deal k (x m) (hand k x m)

def ready (C : Word → Nat) (c : Rate) (k : Nat) (a : Card) :=
  ∀ j, j < k+1 → U j (fun z => C (a.2 ++ z) = c (max a.1 j))

variable {k : Nat} {C : Word → Nat} {c : Rate} {a : Card}

theorem distribute (r : ready C c k a) :
    U k (fun w => ∀ j, j < k+1 → ready C c k (max a.1 j,a.2 ++ slide k j w)) := by
  apply Grove.meetAll (stays k).1
  intro j b
  unfold ready
  apply Grove.meetAll (a:=k+1) (stays k).1
  intro i h
  have e := r (max j i) (by omega)
  rw [← rule j i,← slides (k:=k) (j:=j) (by omega)] at e
  simpa only [prod,fold,Function.comp_def,List.append_assoc,Nat.max_assoc] using e

def Ready (C : Word → Nat) (c : Rate) (k : Nat) (D : List Card) :=
  ∀ a ∈ D, ready C c k a

theorem chooseMore {D} (r : Ready C c k D) (t : Nat) :
    ∃ w, block k t w ∧ Ready C c k (deal k w D) := by
  let F : Card → Test := fun a w =>
    ∀ j, j < k+1 → ready C c k (max a.1 j,a.2 ++ slide k j w)
  have s : U k (allOf (D.map F)) := by
    apply (stays k).1.inter
    intro p e
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp e
    exact distribute (r a m)
  obtain ⟨w,b,h⟩ := (stays k).1.some ((stays k).1.meet ((stays k).2 t) s)
  refine ⟨w,b,?_⟩
  intro x l
  obtain ⟨a,u,v⟩ := List.mem_flatMap.mp l
  obtain ⟨j,p,rfl⟩ := List.mem_map.mp v
  exact h _ (List.mem_map_of_mem u) j (List.mem_range.mp p)

def fence (t : Nat) (x : Nat → Word) : Nat → Nat
  | 0 => t
  | i+1 => edge (x i)+1

def Chain (k t : Nat) (x : Nat → Word) := ∀ i, block k (fence t x i) (x i)

theorem infinite (k t : Nat) (C : Word → Nat) {n} (u : ∀ x, C x < n) :
    ∃ x, Chain k t x ∧ ∃ c : Rate, ∀ m, ∀ a ∈ hand k x m, C a.2 = c a.1 := by
  have z (j) := Grove.dye (stays j).1 C (List.range n) (fun x => List.mem_range.mpr (u x))
  let c (j) := choose (z j)
  let S := Nat × Subtype (Ready C c k)
  have b : Ready C c k [(0,[])] := by
    intro a e j _
    rw [List.mem_singleton.mp e]
    simpa using (show U j (fun w => C w = c j) from choose_spec (z j))
  let ask := fun s : S => chooseMore s.2.property s.1
  let pick := fun s : S => choose (ask s)
  let run : Nat → S := Nat.rec (t,⟨_,b⟩) (fun _ s =>
      (edge (pick s)+1,⟨_,(choose_spec (ask s)).2⟩))
  let x (j) := pick (run j)
  have hs (m) : hand k x m = (run m).2.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [hand,ih]
  refine ⟨x,?_,c,?_⟩
  · intro i
    have l : fence t x i = (run i).1 := by cases i <;> rfl
    rw [l]
    exact (choose_spec (ask (run i))).1
  intro m a e
  rw [hs] at e
  have p : C (a.2 ++ []) = c (max a.1 0) :=
    (run m).2.property a e 0 (Nat.succ_pos _)
  simpa using p

end Stacks

end
end TreeColors
