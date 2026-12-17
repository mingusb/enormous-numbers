import ColorOdd

/-! Direct products of cyclic groups of two-power order. The comparison
allows every injective homomorphism between the actual finite products. -/
namespace TreeColors
noncomputable section
namespace Abelian

abbrev Shape := List Nat
abbrev Cyc (a : Nat) := Fin (2^a)

def space : Shape → Type
  | [] => Unit
  | a::s => Cyc a × space s
def nilAt (a : Nat) : Cyc a := ⟨0,Nat.pow_pos (by decide)⟩
def plus {a : Nat} (x y : Cyc a) : Cyc a :=
  ⟨(x.val+y.val) % 2^a,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
def origin : (s : Shape) → space s
  | [] => ()
  | a::s => (nilAt a,origin s)
def add : (s : Shape) → space s → space s → space s
  | [],_,_ => ()
  | _::s,(x,u),(y,v) => (plus x y,add s u v)

def Fits (s t : Shape) := ∃ f : space s → space t,
  f (origin s) = origin t ∧ (∀ x y, f (add s x y) = add t (f x) (f y)) ∧
  ∀ x y, f x = f y → x = y
def Small (b : Nat) (s : Shape) := (∀ a ∈ s, 0 < a) ∧ s.sum ≤ b^3
def run (n : Nat) := record Fits (fun i => Small (n+i))

end Abelian

def thirtySeventhEntry := Abelian.run thirtySixthEntry

namespace Abelian

variable {a b : Nat} {s t : Shape}

theorem zeroSum (a) : plus (nilAt a) (nilAt a) = nilAt a :=
  Fin.ext (Nat.zero_mod _)

theorem weights (h : a ≤ b) : 2^(b-a) * 2^a = 2^b := by
  rw [← Nat.pow_add,Nat.sub_add_cancel h]

def up (h : a ≤ b) (x : Cyc a) : Cyc b :=
  ⟨2^(b-a)*x.val,Nat.lt_of_lt_of_eq
    (Nat.mul_lt_mul_of_pos_left x.isLt (Nat.pow_pos (by decide))) (weights h)⟩

theorem upSum (h : a ≤ b) (x y : Cyc a) : up h (plus x y) = plus (up h x) (up h y) := by
  apply Fin.ext
  change 2^(b-a) * ((x.val+y.val) % 2^a) =
    (2^(b-a)*x.val+2^(b-a)*y.val) % 2^b
  rw [← Nat.mul_mod_mul_left,weights h,Nat.mul_add]

theorem upInj (h : a ≤ b) {x y : Cyc a} (e : up h x = up h y) : x = y :=
  Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
    (show 2^(b-a)*x.val = 2^(b-a)*y.val from congrArg Fin.val e))

theorem lift (h : Words.Fits s t) : Fits s t := by
  induction h with
  | nil => exact ⟨id,rfl,fun _ _ => rfl,fun _ _ e => e⟩
  | @drop b s t _ ih =>
    obtain ⟨f,z,g,i⟩ := ih
    refine ⟨fun x => (nilAt b,f x),?_,?_,fun _ _ e => i _ _ (congrArg Prod.snd e)⟩
    · exact Prod.ext rfl z
    intro x y
    exact Prod.ext (zeroSum b).symm (g x y)
  | @keep a b s t e _ ih =>
    obtain ⟨f,z,g,i⟩ := ih
    refine ⟨fun (x,u) => (up e x,f u),?_,?_,?_⟩
    · exact Prod.ext (Fin.ext (Nat.mul_zero _)) z
    · rintro ⟨x,u⟩ ⟨y,v⟩
      exact Prod.ext (upSum e x y) (g u v)
    rintro ⟨x,u⟩ ⟨y,v⟩ w
    exact Prod.ext (upInj e (congrArg Prod.fst w)) (i _ _ (congrArg Prod.snd w))

theorem limited {k} (h : Small k s) : Words.Small (k^3) s := by
  have e (l : List Nat) (p : ∀ a ∈ l, 0 < a) : Words.Small l.sum l := by
    induction l with
    | nil => exact ⟨Nat.le_refl _,by simp⟩
    | cons a l ih =>
      obtain ⟨m,b⟩ := List.forall_mem_cons.mp p
      obtain ⟨w,t⟩ := ih b
      simp only [Words.Small,List.length_cons,List.sum_cons,List.forall_mem_cons]
      exact ⟨by omega,by omega,fun i c => Nat.le_trans (t i c) (Nat.le_add_left ..)⟩
  obtain ⟨b,w⟩ := e s h.1
  exact ⟨Nat.le_trans b h.2,fun i m => Nat.le_trans (w i m) h.2⟩

theorem exactRun (n) : Peak (fun k => ∃ x, Avoid Fits (fun i => Small (n+i)) k x) (run n) := by
  apply recordExact
  · intro x
    obtain ⟨i,j,h,v⟩ := Embeds.higman naturalOrder x
    exact ⟨i,j,h,lift v⟩
  intro i
  obtain ⟨l,h⟩ := Words.options ((n+i)^3)
  exact ⟨l,fun _ b => h _ (limited b)⟩

end Abelian

end
end TreeColors
