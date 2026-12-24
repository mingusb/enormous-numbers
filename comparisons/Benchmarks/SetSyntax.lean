import Cited
namespace SetCoding
open Descriptive Descriptive.GameComparison TreeNumber BeepName
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

abbrev Z := ZFSet.{0}
abbrev N := zfNumeral
abbrev W := ZFSet.range zfNumeral
abbrev E (s x y : Z) : Prop := ZFSet.pair x y ∈ s

def slot (i : ℕ) : V := fun d => d-i
def Sat (d : ℕ) (ρ : Assignment) (p : F) : Prop := satisfiesSet (p d) ρ

variable {d i j k : ℕ} {ρ : Assignment} {p q : F} {f : V → F}
theorem memS : Sat d ρ (mem (slot i) (slot j)) ↔ ρ (d-i) ∈ ρ (d-j) := Iff.rfl
theorem eqS : Sat d ρ (eqv (slot i) (slot j)) ↔ ρ (d-i) = ρ (d-j) := Iff.rfl
theorem negS : Sat d ρ (neg p) ↔ ¬ Sat d ρ p := Iff.rfl
theorem bothS : Sat d ρ (both p q) ↔ Sat d ρ p ∧ Sat d ρ q := Iff.rfl
theorem impS : Sat d ρ (imp p q) ↔ (Sat d ρ p → Sat d ρ q) := by
  unfold imp
  rw [negS,bothS,negS]
  tauto
theorem iffS : Sat d ρ (iffF p q) ↔ (Sat d ρ p ↔ Sat d ρ q) := by
  rw [iffF,bothS,impS,impS]
  exact iff_iff_implies_and_implies.symm
theorem altS : Sat d ρ (alt p q) ↔ (Sat d ρ p ∨ Sat d ρ q) := by
  rw [alt,negS,bothS,negS,negS]
  tauto
theorem exS : Sat d ρ (someF f) ↔ ∃ x, Sat (d+1) (bindSet x ρ) (f (slot (d+1))) := Iff.rfl
theorem allS : Sat d ρ (allF f) ↔ ∀ x, Sat (d+1) (bindSet x ρ) (f (slot (d+1))) := by
  rw [allF,negS,exS]
  simp only [negS,not_exists,not_not]
theorem prev {z : Z} (h : i ≤ d) : bindSet z ρ (d+1-i) = ρ (d-i) := by
  rw [show d + 1 - i = d - i + 1 by omega]
  rfl
theorem now {z : Z} : bindSet z ρ 0 = z := rfl
theorem pairDef (p a b : Z) :
    (∀ z : Z, z ∈ p ↔ (∀ w : Z, w ∈ z ↔ w = a) ∨ (∀ w : Z, w ∈ z ↔ w = a ∨ w = b)) ↔
    p = ZFSet.pair a b := by
  have one (z : Z) : (∀ w : Z, w ∈ z ↔ w = a) ↔ z = {a} := by
    exact ⟨fun h => ZFSet.ext fun x => (h x).trans ZFSet.mem_singleton.symm,
      by rintro rfl x; exact ZFSet.mem_singleton⟩
  have two (z : Z) : (∀ w : Z, w ∈ z ↔ w = a ∨ w = b) ↔ z = {a,b} := by
    exact ⟨fun h => ZFSet.ext fun x => (h x).trans ZFSet.mem_pair.symm,
      by rintro rfl x; exact ZFSet.mem_pair⟩
  simp only [one,two]
  exact ⟨fun h => ZFSet.ext fun x => (h x).trans ZFSet.mem_pair.symm,
    by rintro rfl x; exact ZFSet.mem_pair⟩

theorem pairS (a : i ≤ d) (b : j ≤ d) (c : k ≤ d) :
    Sat d ρ (pair (slot i) (slot j) (slot k)) ↔ ρ (d-i) = ZFSet.pair (ρ (d-j)) (ρ (d-k)) := by
  simp (disch := omega) only [pair,allS,iffS,altS,eqS,memS,prev,Nat.sub_self,now]
  exact pairDef _ _ _

theorem relS (a : i ≤ d) (b : j ≤ d) (c : k ≤ d) :
    Sat d ρ (rel (slot i) (slot j) (slot k)) ↔ E (ρ (d-i)) (ρ (d-j)) (ρ (d-k)) := by
  simp (disch := omega) only [rel,exS,bothS,memS,pairS,prev,Nat.sub_self,now]
  exact ⟨by rintro ⟨_,h,rfl⟩; exact h,fun h => ⟨_,h,rfl⟩⟩

theorem zeroS (a : i ≤ d) :
    Sat d ρ (zeroF (slot i)) ↔ ρ (d-i) = N 0 := by
  simp (disch := omega) only [zeroF,negS,exS,memS,prev,Nat.sub_self,now,not_exists]
  exact (ZFSet.eq_empty _).symm

theorem succS (a : i ≤ d) (b : j ≤ d) :
    Sat d ρ (succF (slot i) (slot j)) ↔ ρ (d-j) = insert (ρ (d-i)) (ρ (d-i)) := by
  simp (disch := omega) only [succF,allS,iffS,memS,altS,eqS,prev,Nat.sub_self,now]
  exact ⟨fun h => ZFSet.ext fun x => (h x).trans ZFSet.mem_insert_iff.symm,
    fun h x => by rw [h,ZFSet.mem_insert_iff]⟩

theorem natS (a : i ≤ d) :
    Sat d ρ (natural (slot i)) ↔ ρ (d-i) ∈ W := by
  have h := natCheck (fun _ => ρ (d-i))
  change Sat 1 (fun _ => ρ (d-i)) (natural (slot 1)) ↔ _ at h
  simp (disch := omega) only [natural,allS,impS,bothS,exS,zeroS,memS,succS,
    prev,Nat.sub_self,now] at h ⊢
  exact h.trans ((exists_congr fun _ => eq_comm).trans ZFSet.mem_range.symm)

def Plus (f : V → V → F) (n : ℕ) : Prop :=
  ∀ {d i j : ℕ} {ρ : Assignment} {m : ℕ}, i ≤ d → j ≤ d → ρ (d-i) = N m →
    (Sat d ρ (f (slot i) (slot j)) ↔ ρ (d-j) = N (m+n))

theorem onePlus : Plus succF 1 := by
  intro d i j ρ m a b h
  rw [succS a b,h]
  rfl

theorem composePlus {p q : V → V → F} {n k : ℕ} (hp : Plus p n) (hq : Plus q k) :
    Plus (compose p q) (n+k) := by
  intro d i j ρ m a b h
  rw [compose,exS]
  have left (x : Z) : Sat (d+1) (bindSet x ρ) (p (slot i) (slot (d+1))) ↔
      x = N (m+n) := by
    rw [hp (by omega) (by omega) ((prev a).trans h),Nat.sub_self,now]
  simp only [bothS,left,exists_eq_left]
  rw [hq (m:=m+n) (by omega) (by omega) (by rw [Nat.sub_self,now]),prev b,Nat.add_assoc]

theorem tenPlus {p : V → V → F} {n : ℕ} (h : Plus p n) : Plus (ten p) (10*n) := by
  have t : Plus (compose p p) (n+n) := composePlus h h
  have f : Plus (compose (compose p p) (compose (compose p p) p)) (n+n+(n+n+n)) := composePlus t (composePlus t h)
  have e : 10*n = (n+n+(n+n+n))+(n+n+(n+n+n)) := by omega
  rw [e]
  intro d i j ρ m a b he
  exact composePlus f f a b he

theorem kilo : Plus thousand 1000 := tenPlus (tenPlus (tenPlus onePlus))

theorem kiloS (a : i ≤ d) (b : j ≤ d) :
    (ρ (d-i) = N 0 ∧ Sat d ρ (thousand (slot i) (slot j))) ↔
    (ρ (d-i) = N 0 ∧ ρ (d-j) = N 1000) := by
  exact and_congr_right fun h => kilo a b h

theorem num_mem (n m : ℕ) : N n ∈ N m ↔ n < m := by
  refine ⟨fun h => ?_,numeralMem n m⟩
  obtain ⟨k,lt,e⟩ := (smaller _ _).mp h
  exact zfNumeralInjective e ▸ lt

theorem forNat {p : Z → Prop} : (∀ y ∈ W, p y) ↔ ∀ n, p (N n) := by
  exact ⟨fun h n => h _ (ZFSet.mem_range_self n),by
    intro h y hy
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hy
    exact h n⟩
theorem exNat {p : Z → Prop} : (∃ y ∈ W, p y) ↔ ∃ n, p (N n) := by
  constructor
  · rintro ⟨y,m,h⟩
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp m
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩; exact ⟨_,ZFSet.mem_range_self n,h⟩
theorem forFin {p : Z → Prop} {n : ℕ} :
    (∀ y ∈ N n, p y) ↔ ∀ k < n, p (N k) := by
  exact ⟨fun h k hk => h _ (numeralMem _ _ hk),by
    intro h y hy
    obtain ⟨k,hk,e⟩ := (smaller _ _).mp hy
    subst y
    exact h k hk⟩
theorem exFin {p : Z → Prop} {n : ℕ} :
    (∃ y ∈ N n, p y) ↔ ∃ k < n, p (N k) := by
  constructor
  · rintro ⟨y,m,h⟩
    obtain ⟨k,lt,e⟩ := (smaller _ _).mp m
    subst y
    exact ⟨k,lt,h⟩
  · rintro ⟨k,lt,h⟩; exact ⟨_,numeralMem _ _ lt,h⟩

end
end SetCoding
