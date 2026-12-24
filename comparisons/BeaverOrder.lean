import DirectBounds

/- A new marked state exits one step after the simulated halt. -/
namespace BeaverOrder
open Dovetail BlogExample BoardTransfer.Frame
set_option maxHeartbeats 2000000
set_option autoImplicit false
def stopRow : Action × Action := (.halt,.halt)
def route (n : Nat) : Action → Action
  | .halt => .go false true n
  | a => a

def extend (m : Machine) (n k : Nat) : Machine :=
  m.map (fun x => (route n x.1, route n x.2)) ++ List.replicate (k+1) stopRow

theorem routed {a : Action} {n : Nat} (ha : a.legal n) (k : Nat) :
    (route n a).legal (n+(k+1)) := by
  cases a with
  | halt => exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
  | go w d t => exact Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)

theorem table {m : Machine} {n : Nat} (hm : m ∈ tables n) (k : Nat) :
    extend m n k ∈ tables (n+(k+1)) := by
  have ⟨len,valid⟩ := (job_table m n).mp hm
  have elen : (extend m n k).length = n+(k+1) := by simp [extend,len]
  apply (job_table _ _).mpr
  refine ⟨elen, ?_⟩
  intro r hr
  change r.1.legal (extend m n k).length ∧ r.2.legal (extend m n k).length
  rw [elen]
  rcases List.mem_append.mp hr with left|right
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp left
    have z : a.1.legal m.length ∧ a.2.legal m.length := valid a h
    rw [len] at z
    exact ⟨routed z.1 k, routed z.2 k⟩
  · rw [(List.mem_replicate.mp right).2]
    exact ⟨True.intro,True.intro⟩

theorem lookup {m : Machine} {n : Nat} (hm : m ∈ tables n) (k : Nat) (x : Head)
    (hx : x.state < n) :
    instruction (extend m n k) x = route n (instruction m x) ∧ (instruction m x).legal n := by
  have ⟨len,valid⟩ := (job_table _ _).mp hm
  have h : x.state < m.length := len.symm ▸ hx
  have leg : (m[x.state]).1.legal m.length ∧ (m[x.state]).2.legal m.length :=
    valid _ (List.getElem_mem h)
  rw [len] at leg
  unfold instruction extend
  rw [List.getElem?_append_left (by simpa only [List.length_map] using h),
    List.getElem?_map, List.getElem?_eq_getElem h]
  cases e : x.right.headD false <;> simp [leg.1,leg.2]

theorem sim {m : Machine} {n : Nat} (hm : m ∈ tables n) (hn : n > 0) (k t : Nat)
    (x : Head) (hr : run ⟨m,[]⟩ t = some x) :
    run ⟨extend m n k,[]⟩ t = some x ∧ x.state < n := by
  induction t generalizing x with
  | zero =>
    change some (Head.mk 0 [] []) = some x at hr
    cases hr
    exact ⟨rfl,hn⟩
  | succ t ih =>
    rw [run] at hr ⊢
    cases e : run ⟨m,[]⟩ t with
    | none => rw [e] at hr; cases hr
    | some y =>
      have ⟨shared,small⟩ := ih y e
      have ⟨l,ok⟩ := lookup hm k y small
      rw [e] at hr
      rw [shared]
      change step (extend m n k) (some y) = some x ∧ _
      change step m (some y) = some x at hr
      simp only [step] at hr ⊢
      rw [l]
      cases c : instruction m y with
      | halt => rw [c] at hr; cases hr
      | go w d u =>
        rw [c] at hr ok
        cases d <;> cases hr <;> exact ⟨rfl,ok⟩

theorem after {m : Machine} {n : Nat} (hm : m ∈ tables n) (hn : n > 0) (k t : Nat)
    (live : run ⟨m,[]⟩ t ≠ none) (done : run ⟨m,[]⟩ (t+1) = none) :
    last (BoardTransfer.Frame.history (extend m n k)) n (t+1) := by
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp live
  have ⟨same,small⟩ := sim hm hn k t x hx
  have ending : instruction m x = .halt := by
    rw [run,hx] at done
    change step m (some x) = none at done
    cases a : instruction m x with
    | halt => rfl
    | go w d u => cases d <;> simp [step,a] at done
  let y := Head.mk n (false :: x.left) x.right.tail
  have next : run ⟨extend m n k,[]⟩ (t+1) = some y := by
    rw [run,same]
    change step (extend m n k) (some x) = some y
    simp only [step]
    rw [(lookup hm k x small).1,ending]
    rfl
  have halt : run ⟨extend m n k,[]⟩ (t+1+1) = none := by
    rw [run,next]
    have len := ((job_table _ _).mp hm).1
    change step (extend m n k) (some y) = none
    have lastAct : instruction (extend m n k) y = .halt := by
      unfold instruction extend
      rw [List.getElem?_append_right (by simp [y,len])]
      simp [y,len,stopRow]
    simp [step,lastAct]
  constructor
  · unfold signal BoardTransfer.Frame.history
    rw [next]
    exact ⟨rfl,rfl⟩
  · intro u hu
    apply Nat.le_of_not_gt
    intro late
    have q := hu.1
    unfold BoardTransfer.Frame.history at q
    rw [still halt late] at q
    cases q

theorem comparison (n k : Nat) (pos : n > 0) : BBB (n+(k+1)) > BB n := by
  let b := BBB (n+(k+1))
  have lastBound := (bbb_spec (n+(k+1)) b).mp (Nat.le_refl _)
  have positive : b > 0 := by
    let m := List.replicate n stopRow
    have tm : m ∈ tables n := by
      apply (job_table _ _).mpr
      refine ⟨List.length_replicate, ?_⟩
      intro a ha
      rw [(List.mem_replicate.mp ha).2]
      exact ⟨True.intro,True.intro⟩
    have stop : run ⟨m,[]⟩ 1 = none := by simp [run,Dovetail.start,step,instruction,m,stopRow,pos]
    have z := lastBound _ (table tm k) n (by omega) 1 (after tm pos k 0 (by simp [run,Dovetail.start]) stop)
    omega
  apply Nat.lt_of_le_of_lt _ (show b-1 < b by omega)
  apply (bb_spec n (b-1)).mpr
  intro m len valid stops
  have tm := (job_table m n).mpr ⟨len,valid⟩
  have ⟨done,first⟩ := delay_spec stops
  apply still done
  cases e : delay ⟨m,[]⟩ with
  | zero => omega
  | succ t =>
    rw [e] at done
    have uns : run ⟨m,[]⟩ t ≠ none := fun bad => by have := first t bad; omega
    have z := lastBound _ (table tm k) n (by omega) _ (after tm pos k t uns done)
    omega

theorem concrete : BBB 1000 > BB 100 := comparison 100 899 (by decide)

#print axioms concrete
end BeaverOrder
