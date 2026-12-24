import SetTables
namespace SetCoding
open Descriptive Descriptive.GameComparison TreeNumber BeepName
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 700000
open Dovetail BoardTransfer.Frame BlogExample

attribute [local irreducible] Descriptive.zfNumeral
theorem low {i : ℕ} (h : i < 1000) : N i ∈ N 1000 := num_mem i 1000 |>.mpr h

def Side (s : Z) (t : ℕ) (bits : Line) := ∀ k, E s (N t) (N k) ↔ bits k = true
def Shows (T : Tape) (t : ℕ) (o : Option Head) :=
  (N t ∈ T.a ↔ (view o).live = true) ∧ E T.q (N t) (N (view o).state) ∧
  (N t ∈ T.c ↔ (view o).read = true) ∧
  Side T.l t (view o).left ∧ Side T.r t (view o).right

variable {T : Tape} {C : Col} {t : ℕ} {h : Head}
theorem uniqueness {s f x y z : Z} (h : Total s f) (hx : x ∈ s)
    (hy : y ∈ N 1000) (hz : z ∈ N 1000) (a : E f x y) (b : E f x z) : y = z := by
  obtain ⟨_,_,_,e⟩ := h x hx
  exact (e _ hy a).symm.trans (e _ hz b)
theorem stopped : Stopped T t ↔ Shows T t none := by
  simp only [Stopped,Blank,Shows,view,Side,Bool.false_eq_true,iff_false,forall_and]
theorem init : (N 0 ∈ T.a ∧ Blank T 0) ↔ Shows T 0 (some ⟨0,[],[]⟩) := by
  simp [Blank,Shows,view,Side,bit,forall_and]
theorem consSide {s : Z} {v : Bool} {l : List Bool} :
    Side s t (bit (v :: l)) ↔ (E s (N t) (N 0) ↔ v = true) ∧
      ∀ k, E s (N t) (N (k+1)) ↔ bit l k = true := by
  constructor
  · intro a
    exact ⟨a 0,fun k => a (k+1)⟩
  · rintro ⟨a,b⟩ (_|k)
    · exact a
    · exact b k

theorem moving {c l r : Z} {a b : List Bool} {w : Bool} {v : Prop}
    (hl : Side l t (bit a)) (hr : Side r t (bit b)) (ev : v ↔ w = true) :
    Shift c l r t v ↔ (N (t+1) ∈ c ↔ b.headD false = true) ∧
      Side l (t+1) (bit (w::a)) ∧ Side r (t+1) (bit b.tail) := by
  rw [consSide]
  unfold Side at hl hr ⊢
  simp only [Shift,hr,hl,ev,bit_zero,forall_and,bit_tail,and_assoc]

theorem exec_next {M : Machine} (hC : Total (N 1000) C.f) (hi : h.state < 1000)
    (now : Shows T t (some h)) (ci : Instr C h.state (Dovetail.instruction M h)) :
    Exec T t (N h.state) C ↔ Shows T (t+1) (step M (some h)) := by
  obtain ⟨_,_,_,left,right⟩ := now
  simp only [view] at left right
  simp only [step]
  cases e : Dovetail.instruction M h with
  | halt =>
    rw [e] at ci
    change N h.state ∈ C.h at ci
    simp only [Exec,ci,not_true_eq_false,IsEmpty.forall_iff,true_implies,
      and_true,stopped]
  | go v d j =>
    rw [e,Instr] at ci
    obtain ⟨live,vw,dw,bound,edge⟩ := ci
    have target : (∃ y ∈ N 1000, E C.f (N h.state) y ∧ E T.q (N (t+1)) y) ↔
        E T.q (N (t+1)) (N j) := by
      constructor
      · rintro ⟨y,b,m,tgt⟩
        rw [uniqueness hC (low hi) (low bound) b edge m]
        exact tgt
      · exact fun h => ⟨_,low bound,edge,h⟩
    cases d
    · simp [Exec,live,target,dw,moving right left vw,Shows,view]
      exact fun _ _ _ => and_comm
    · simp [Exec,live,target,dw,moving left right vw,Shows,view]

def Transition (T : Tape) (t : ℕ) (L H : Col) :=
  (N t ∉ T.a → Stopped T (t+1)) ∧
    ∀ q ∈ N 1000, (N t ∈ T.a ∧ E T.q (N t) q) →
      (N t ∉ T.c → Exec T t q L) ∧ (N t ∈ T.c → Exec T t q H)

theorem step_exact {M : Machine} {L H : Col} (enc : Encodes M L H)
    (ht : Total W T.q) (o : Option Head) (small : (view o).state < 1000) (now : Shows T t o) :
    Transition T t L H ↔ Shows T (t+1) (step M o) := by
  cases o with
  | none =>
    have ina : N t ∉ T.a := (stopped.mpr now).1
    simp [Transition,ina,stopped,step]
  | some x =>
    change x.state < 1000 at small
    have active : N t ∈ T.a := now.1.mpr rfl
    have atState : E T.q (N t) (N x.state) := now.2.1
    have read : N t ∈ T.c ↔ x.right.headD false = true := now.2.2.1
    have row : Transition T t L H ↔
        ((N t ∉ T.c → Exec T t (N x.state) L) ∧ (N t ∈ T.c → Exec T t (N x.state) H)) := by
      constructor
      · exact fun a => a.2 _ (low small) ⟨active,atState⟩
      · intro a
        refine ⟨fun bad => (bad active).elim,?_⟩
        rintro q hq ⟨_,mem⟩
        have e := uniqueness ht (ZFSet.mem_range_self t) hq (low small) mem atState
        subst q
        exact a
    rw [row]
    obtain ⟨c1,c2⟩ := enc.2.2 _ small
    have ins : Dovetail.instruction M x = Cell M x.state (x.right.headD false) := rfl
    cases e : x.right.headD false with
    | false =>
      rw [e] at ins
      simp only [read,e,Bool.false_eq_true,not_false_eq_true,true_implies,false_implies,and_true]
      exact exec_next enc.1 small now (ins.symm ▸ c1)
    | true =>
      rw [e] at ins
      simp only [read,e,not_true_eq_false,true_implies,false_implies,true_and]
      exact exec_next enc.2.1 small now (ins.symm ▸ c2)

end
end SetCoding
