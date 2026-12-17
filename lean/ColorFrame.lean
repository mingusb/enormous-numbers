import ColorRich

/-! Simultaneous Ramsey selection of variable-word boxes. Each new box
has more independent holes than the entire width of its predecessor. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

open Blocks Ramsey

def options (a : Nat) (s : Frame) :=
  ((menu a s.length).filter (fun w => decide (Good a w ∧ w.length = s.length))).map
    (fun w => encode (spread s w))

theorem any {a} (h : 0 < a) (s) : ∃ z, z ∈ options a s := by
  have r := zeros h s.length
  have e : (List.replicate s.length 0).length = s.length := List.length_replicate
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨has r (Nat.le_of_eq e),
    decide_eq_true ⟨r,e⟩⟩,rfl⟩⟩

theorem spec {a s z} (g : Fit a s) (h : z ∈ options a s) :
    lengthOf z = width s ∧ z ∈ (menu a (width s)).map encode := by
  obtain ⟨w,p,rfl⟩ := List.mem_map.mp h
  obtain ⟨m,e⟩ := of_decide_eq_true (List.mem_filter.mp p).2
  obtain ⟨v,t⟩ := fits g e m
  exact ⟨(measures _).trans t,List.mem_map.mpr ⟨_,has v (Nat.le_of_eq t),rfl⟩⟩

def consume : Task → Nat → Task
  | (0,P),_ => (0,P)
  | (k+1,P),x => (k,consTest x P)

def advance (a : Nat) (l : List Task) (s : Frame) :=
  l ++ l.flatMap (fun t => (options a s).map (consume t))

variable {U : Collection} {a : Nat}

theorem chooseFrame (u : Ultra U) (rich : ∀ p, U p → Thick a p)
    (l : List Task) (v : ready U l) (m : Nat) :
    ∃ s, Fit a s ∧ m ≤ s.length ∧ ready U (advance a l s) := by
  let L := l.map (fun p x => valid U (consume p x))
  have r : From U L := by
    intro q h
    obtain ⟨⟨_|k,P⟩,b,rfl⟩ := List.mem_map.mp h
    · exact u.all (fun _ => v _ b)
    exact v _ b
  obtain ⟨s,g,t,e⟩ := rich _ (u.hit r) m
  refine ⟨s,g,t,?_⟩
  intro q b
  rcases List.mem_append.mp b with w|w
  · exact v _ w
  obtain ⟨p,h,r⟩ := List.mem_flatMap.mp w
  obtain ⟨i,d,rfl⟩ := List.mem_map.mp r
  obtain ⟨y,z,rfl⟩ := List.mem_map.mp d
  obtain ⟨b,c⟩ := of_decide_eq_true (List.mem_filter.mp z).2
  exact e y b c _ (List.mem_map.mpr ⟨p,h,rfl⟩)

def Tower (a : Nat) (f : Nat → Frame) :=
  (∀ i, Fit a (f i)) ∧ 0 < (f 0).length ∧ ∀ i, width (f i) < (f (i+1)).length

def depths (f : Nat → Frame) : Rate := fun i => width (f i)

theorem Tower.inc {f} (t : Tower a f) : Increases (depths f) :=
  increasesOfStep (fun i => Nat.lt_of_lt_of_le (t.2.2 i) (widthGE (t.1 _)))

def Select (a r : Nat) (f : Nat → Frame) (g z : Rate) :=
  ∀ i, i < r → z i ∈ options a (f (g i))

theorem follows {f : Nat → Frame} {B : Nat → List Task} (ok : ∀ i, ready U (B i))
    (step : ∀ i, B (i+1) = advance a (B i) (f i)) (r : Nat) (P : Test)
    (i : Nat) (e : (r,P) ∈ B i) {g z : Rate}
    (p : Increases g) (j : i ≤ g 0) (m : Select a r f g z) : P (chunk r z) := by
  have keep {i j} (h : i ≤ j) {t} (b : t ∈ B i) : t ∈ B j := by
    induction h with
    | refl => exact b
    | @step k _ ih => rw [step]; exact List.mem_append_left _ ih
  induction r generalizing P i g z with
  | zero => exact ok i _ e
  | succ r ih =>
    have b : (r,consTest (z 0) P) ∈ B (g 0+1) := by
      rw [step]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,keep j e,
        List.mem_map.mpr ⟨_,m 0 (Nat.succ_pos _),rfl⟩⟩)
    exact ih _ _ b (g:=fun i => g (i+1)) (z:=fun i => z (i+1))
      (fun _ _ l => p (Nat.succ_lt_succ l)) (p (Nat.lt_succ_self 0))
      (fun i l => m _ (Nat.succ_lt_succ l))

theorem infinite (ha : 0 < a) (r d : Nat) (C : Paint) (b : ∀ w, C w < d) :
    ∃ f, Tower a f ∧ ∃ c, ∀ g z, Increases g → Select a r f g z → C (chunk r z) = c := by
  obtain ⟨U,u,e⟩ := rich ha
  obtain ⟨c,_,v⟩ := uniform u r d C b
  let P : Test := fun w => C w = c
  let State := Nat × Subtype (ready U)
  let init : State := (1,⟨[(r,P)],by
    intro p h
    rw [List.mem_singleton.mp h]
    exact v⟩)
  let next := fun s : State => chooseFrame u e s.2.val s.2.property s.1
  let x := fun s : State => choose (next s)
  let tr : State → State := fun s =>
    (width (x s)+1,⟨advance a s.2.val (x s),(choose_spec (next s)).2.2⟩)
  let z : Nat → State := Nat.rec init (fun _ s => tr s)
  let f := fun i => x (z i)
  let B := fun i => (z i).2.val
  have h : Tower a f := ⟨fun i => (choose_spec (next (z i))).1,
    (choose_spec (next init)).2.1,fun i => (choose_spec (next (z (i+1)))).2.1⟩
  exact ⟨f,h,c,fun _ _ p m => follows (B:=B) (fun i => (z i).2.property)
    (fun _ => rfl) r P 0 List.mem_cons_self p (Nat.zero_le _) m⟩

end Alphabet

end
end TreeColors
