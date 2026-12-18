import ReturnWalk

namespace ReturnLaw

/-- Apply exactly two moves per requested return bit. The previous bit
records whether the current position is 0 (true) or 2 (false). -/
def route (prev : Bool) : Tape → Tape
  | [] => []
  | b :: bs => prev :: (!b) :: route b bs

theorem routeLength (prev : Bool) (bs : Tape) :
    (route prev bs).length = 2*bs.length := by
  induction bs generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    rw [route,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

theorem routeHeads (prev : Bool) (bs : Tape) (i : Nat) (hi : i < bs.length) :
    (!prev).toNat + heads ((route prev bs).take (2*(i+1))) =
      i+1 + (!bs[i]).toNat := by
  induction bs generalizing prev i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      cases prev <;> cases b <;> rfl
    | succ i =>
      have e := ih b i (by simpa using hi)
      rw [route,show 2*(i.succ+1) = (2*(i+1)).succ.succ by omega,
        List.take_succ_cons, List.take_succ_cons, heads, heads, List.getElem_cons_succ]
      cases prev <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_false, Bool.toNat_true]
        <;> omega

theorem replay (bs : Tape) : report bs.length (route true bs) = bs := by
  unfold report
  apply List.ext_getElem
  · simp
  intro i hi he
  rw [List.getElem_map,List.getElem_range,home]
  have a := routeHeads true bs i he
  simp only [Bool.not_true, Bool.toNat_false, Nat.zero_add] at a
  rw [a]
  cases bs[i] <;> simp

theorem allTickets (ns : List Nat) (t : Ticket) :
    t ∈ pool ns ↔ t.map List.length = ns := by
  constructor
  · induction ns generalizing t with
    | nil => simp [pool]
    | cons n ns ih =>
      intro h
      obtain ⟨w,_,e⟩ := List.mem_flatMap.mp h
      obtain ⟨ys,y,rfl⟩ := List.mem_map.mp e
      rw [List.map_cons,ih ys y]
      simp [report]
  · intro e
    subst ns
    induction t with
    | nil => simp [pool]
    | cons bs t ih =>
      rw [List.map_cons,pool]
      have h : route true bs ∈ words (2 * bs.length) :=
        coverTape.mpr (routeLength true bs)
      exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,ih,by rw [replay]⟩⟩

private theorem hitPos (ys : List Ticket) (t : Ticket) :
    0 < hits ys (fun row => decide (row = t)) ↔ t ∈ ys := by
  rw [hits, List.length_pos_iff_exists_mem]
  simp

theorem exactSupport {ns : List Nat} {ys : List Ticket} (e : Exact (pool ns) ys)
    (t : Ticket) : t ∈ ys ↔ t.map List.length = ns := by
  have u : 0 < (pool ns).length := by
    rw [List.length_pos_iff_exists_mem]
    refine ⟨ns.map (fun n => List.replicate n false), (allTickets _ _).mpr ?_⟩
    simp [List.map_map,Function.comp_def]
  rw [← allTickets, ← hitPos, ← hitPos]
  have h := e.2 (fun row => decide (row = t))
  have v := congrArg (fun n => 0 < n) h
  change (0 < _ * _) = (0 < _ * _) at v
  have pos {a b : Nat} (hb : 0 < b) : 0 < a*b ↔ 0 < a := by
    cases a with
    | zero => simp
    | succ a => exact iff_of_true (Nat.mul_pos (Nat.succ_pos _) hb) (Nat.succ_pos _)
  rw [pos e.1, pos u] at v
  exact iff_of_eq v.symm

end ReturnLaw
