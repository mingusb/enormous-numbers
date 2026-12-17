import ColorEngines

/-! Transport on a ring of cities. A signed integer gives net flow
along each link. Adjacent differences specify all city demands except
the last, which is forced by conservation. -/
namespace TreeColors
noncomputable section
namespace Freight

def demands : List Int → List Int
  | [] => []
  | [_] => [0]
  | x::y::l => (x-y) :: demands (y::l)

def cost : List Int → Nat
  | [] => 0
  | x::l => x.natAbs + cost l

def center (t : Int) (l : List Int) := l.map (fun x => x-t)
def work (l : List Int) (t : Int) := cost (center t l)
def saved (l : List Int) (k) :=
  ∃ v, demands v = demands l ∧ cost v ≤ k
def budget (l : List Int) := minimum (saved l)

def left (l : List Int) (t : Int) := l.countP (fun x => decide (x ≤ t))
def right (l : List Int) (t : Int) := l.countP (fun x => decide (t ≤ x))
def median (l : List Int) (t : Int) :=
  l.length ≤ 2*left l t ∧ l.length ≤ 2*right l t

theorem valid (l t) : demands (center t l) = demands l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change (a-t-(b-t)) :: demands (center t (b::l)) = (a-b) :: demands (b::l)
      rw [ih,show a-t-(b-t)=a-b by omega]

theorem sameSize (l) : (demands l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => rw [demands,List.length_cons,ih,List.length_cons];rfl

theorem circulate {l v : List Int} (a : demands v = demands l) :
    ∃ t, v = center t l := by
  have e : v.length = l.length := by rw [← sameSize v,a,sameSize]
  induction l generalizing v with
  | nil => exact ⟨0,List.eq_nil_of_length_eq_zero e⟩
  | cons x l ih =>
    cases v with
    | nil => simp at e
    | cons u v =>
      cases l with
      | nil =>
        have r : v = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj e)
        exact ⟨x-u,by simp [center,r];omega⟩
      | cons y l =>
        cases v with
        | nil => simp at e
        | cons z v =>
          rw [demands,demands] at a
          obtain ⟨s,d⟩ := List.cons.inj a
          obtain ⟨t,q⟩ := ih d (Nat.succ.inj e)
          have k := (List.cons.inj q).1
          refine ⟨t,?_⟩
          change u::z::v = (x-t)::center t (y::l)
          have eq : z=y-t := k
          rw [show u=x-t by omega,q]

theorem costUp (l t) : work l (t+1)+l.length = work l t+2*left l t := by
  induction l with
  | nil => simp [work,center,cost,left]
  | cons x l ih =>
    change (x-(t+1)).natAbs + work l (t+1) + (l.length+1) =
      (x-t).natAbs + work l t + 2*left (x::l) t
    unfold left at *
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> omega

theorem costDown (l t) : work l (t-1)+l.length = work l t+2*right l t := by
  induction l with
  | nil => simp [work,center,cost,right]
  | cons x l ih =>
    change (x-(t-1)).natAbs + work l (t-1) + (l.length+1) =
      (x-t).natAbs + work l t + 2*right (x::l) t
    unfold right at *
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> omega

theorem move (l) {t s : Int} (q : t ≤ s) :
    left l t ≤ left l s ∧ right l s ≤ right l t := by
  induction l with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x l ih =>
    unfold left right at *
    simp only [List.countP_cons,decide_eq_true_eq]
    constructor <;> split <;> split <;> omega

theorem centerMin {l t} : median l t ↔ ∀ s, work l t ≤ work l s := by
  constructor
  · intro u s
    have p (k : Nat) : work l t ≤ work l (t+k) ∧ work l t ≤ work l (t-k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have a := (move l (show t ≤ t+k by omega)).1
        have b := (move l (show t-k ≤ t by omega)).2
        have j := costUp l (t+k)
        have i := costDown l (t-k)
        rw [show t+↑(k+1:Nat) = t+k+1 by omega,show t-↑(k+1:Nat) = t-k-1 by omega]
        unfold median at u
        omega
    rcases Int.le_total t s with h|h
    · have a := (p (s-t).toNat).1
      rwa [show t+↑(s-t).toNat=s by omega] at a
    have a := (p (t-s).toNat).2
    rwa [show t-↑(t-s).toNat=s by omega] at a
  intro u
  have j := costUp l t
  have i := costDown l t
  have p := u (t+1)
  have q := u (t-1)
  unfold median
  omega

theorem optimum (l) : saved l (budget l) ∧ ∀ k, saved l k → budget l ≤ k :=
  minimumSpec ⟨cost l,l,rfl,Nat.le_refl _⟩

theorem exactCost (l t) : budget l = work l t ↔ median l t := by
  have g := optimum l
  have a (s) : budget l ≤ work l s := g.2 _ ⟨center s l,valid l s,Nat.le_refl _⟩
  rw [centerMin]
  constructor
  · intro h s
    rw [← h]
    exact a s
  intro m
  obtain ⟨v,p,q⟩ := g.1
  obtain ⟨s,rfl⟩ := circulate p
  exact Nat.le_antisymm (a t) (Nat.le_trans (m s) q)

theorem existsMedian (l) : ∃ t, median l t := by
  obtain ⟨v,p,q⟩ := (optimum l).1
  obtain ⟨t,rfl⟩ := circulate p
  exact ⟨t,(exactCost l t).mp (Nat.le_antisymm
    ((optimum l).2 _ ⟨_,p,Nat.le_refl _⟩) q)⟩

open Desk

def manifest (f n) (l : List Int) :=
  l.length ≤ n ∧ ∀ x, x ∈ l → Spectrum f n x.natAbs

def service (f n k) := ∀ l, manifest f n l → saved l k
def price (f n) := minimum (service f n)

theorem cap {f n b} (g : ∀ m, Spectrum f n m → m ≤ b)
    (l : List Int) (p : ∀ x, x ∈ l → Spectrum f n x.natAbs) :
    cost l ≤ l.length*b := by
  induction l with
  | nil => simp [cost]
  | cons x l ih =>
    rw [cost,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*b)]
    exact Nat.add_le_add (g _ (p _ List.mem_cons_self)) (ih (fun a h => p a (List.mem_cons_of_mem _ h)))

theorem ready (f n) : service f n (price f n) ∧ ∀ k, service f n k → price f n ≤ k := by
  obtain ⟨b,q⟩ := bounded f n
  apply minimumSpec
  refine ⟨n*b,?_⟩
  intro l h
  exact ⟨l,rfl,Nat.le_trans (cap q l h.2) (Nat.mul_le_mul_right _ h.1)⟩

theorem two (v : Nat) : budget [0,↑v] = v := by
  have m : median [0,↑v] 0 := by
    simp only [median,left,right,List.length_cons,List.length_nil,List.countP_cons,
      List.countP_nil,decide_eq_true_eq]
    split <;> simp <;> omega
  rw [(exactCost _ _).mpr m]
  simp [work,cost,center]

theorem strict : Summit.Lift price := by
  intro f n h p v w a
  have s : manifest f n [0,↑(v+1:Nat)] := by
    refine ⟨by simp;omega,?_⟩
    intro x r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl|rfl
    · exact ⟨.reset,by change 1 ≤ 2*n;omega,.reset⟩
    rw [Int.natAbs_natCast]
    exact Desk.next h w a
  have u := (optimum _).2 _ ((ready f n).1 _ s)
  rwa [two] at u

end Freight

end
end TreeColors
