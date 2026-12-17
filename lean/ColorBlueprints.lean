import ColorSlots

/-! One short program can specify an entire countably branching tree.
Only plans with well-founded presentations are admitted. -/
namespace TreeColors
open Classical
noncomputable section
namespace Blueprints
open Levels Desk

def splitAt (h : Rate) (p : Cmd) (s : List Nat) :=
  ∃ k t, Run h p (s.length::(s++[0])) ((k+1)::t)

inductive Writes (h : Rate) (p : Cmd) : List Nat → Plan → Prop where
  | bud {s} : ¬ splitAt h p s → Writes h p s .bud
  | fan {s a} : splitAt h p s →
      (∀ i, Writes h p (s++[i]) (a i)) → Writes h p s (.fan a)

theorem uniquePlan {h p s t} (a : Writes h p s t) :
    ∀ {u}, Writes h p s u → t = u := by
  induction a with
  | bud a =>
    intro u b
    cases b with
    | bud => rfl
    | fan z => exact False.elim (a z)
  | fan z _ ih =>
    intro u b
    cases b with
    | bud a => exact False.elim (a z)
    | fan _ e => exact congrArg Plan.fan (funext (fun i => ih i (e i)))

def plan (h p) :=
  if e : ∃ t, Writes h p [] t then choose e else Plan.bud

theorem reads {h p t} (a : Writes h p [] t) : plan h p = t := by
  have w : ∃ t, Writes h p [] t := ⟨_,a⟩
  rw [plan,dite_eq_left w]
  exact uniquePlan (choose_spec w) a

def umbrella := Cmd.seq (.seq .swap .inc) (.seq .swap .sub)

theorem opens (h) (s : List Nat) {x l} (u : s++[0] = x::l) :
    splitAt h umbrella s ↔ s.length ≤ x := by
  have q : Run h umbrella (s.length::(s++[0])) ((x+1-s.length)::l) := by
    rw [u]
    exact .seq (.seq .swap .inc) (.seq .swap .sub)
  constructor
  · rintro ⟨k,t,p⟩
    have b := (List.cons.inj (unique q p)).1
    omega
  intro a
  exact ⟨x-s.length,l,by rw [show x-s.length+1=x+1-s.length by omega];exact q⟩

theorem uniformCase (h) (k i) (l : List Nat) (q : l.length+k=i) :
    Writes h umbrella (i::l) (uniform k) := by
  induction k generalizing l with
  | zero =>
    apply Writes.bud
    rw [opens h _ (x:=i) (l:=l++[0]) rfl,List.length_cons]
    omega
  | succ k ih =>
    rw [uniform]
    apply Writes.fan
    · rw [opens h _ (x:=i) (l:=l++[0]) rfl,List.length_cons]
      omega
    intro j
    rw [List.cons_append]
    apply ih
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem includesCanopy (h) : Writes h umbrella [] canopy := by
  refine .fan ((opens h [] (x:=0) (l:=[]) rfl).mpr (Nat.le_refl _)) ?_
  intro i
  exact uniformCase h i i [] (Nat.zero_add i)

theorem hasCanopy (h) : plan h umbrella = canopy := reads (includesCanopy h)

end Blueprints

end
end TreeColors
