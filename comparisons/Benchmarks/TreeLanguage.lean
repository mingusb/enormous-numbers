import TreeCompact
namespace TreeExistence
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open Descriptive Descriptive.GameComparison TreeNumber
open SetCoding (N E Sat slot memS eqS negS bothS altS iffS exS allS impS relS pairS prev now)
structure Data where
  v : Z
  r : Z
  red : Z
  blue : Z

def Data.Has (d : Data) (i x : Z) := E d.v i x
def Data.L (d : Data) (i x y : Z) := E d.r i (ZFSet.pair x y)
def Data.Valid (d : Data) (i : Z) :=
  (∃ a, d.Has i a ∧ ∀ x, d.Has i x → d.L i a x) ∧
    ∀ x, d.Has i x → (x ∈ i ∨ x = i) ∧ ¬(E d.red i x ∧ E d.blue i x) ∧ d.L i x x ∧
    ∀ y, d.Has i y → ((d.L i x y ∧ d.L i y x) → x = y) ∧
    ∀ z, d.Has i z → ((d.L i x y ∧ d.L i y z) → d.L i x z) ∧
      ((d.L i x z ∧ d.L i y z) → d.L i x y ∨ d.L i y x)
def Data.Meet (d : Data) (i x y z : Z) :=
  (d.L i z x ∧ d.L i z y) ∧ ∀ w, d.Has i w → (d.L i w x ∧ d.L i w y) → d.L i w z
def Data.Related (d : Data) (i j : Z) :=
  ∃ f, (∀ x, d.Has i x → ∃ a, d.Has j a ∧ E f x a) ∧
  ∀ x, d.Has i x → ∀ a, d.Has j a → E f x a →
    (E d.red i x ↔ E d.red j a) ∧ (E d.blue i x ↔ E d.blue j a) ∧
     ∀ y, d.Has i y → ∀ b, d.Has j b → E f y b →
      (x = y ↔ a = b) ∧ ∀ z, d.Has i z → ∀ c, d.Has j c → E f z c →
       d.Meet i x y z → d.Meet j a b c

theorem orderSat {d i j k l : ℕ} {ρ : Assignment}
    (a : i ≤ d) (b : j ≤ d) (c : k ≤ d) (e : l ≤ d) :
    Sat d ρ (leT (slot i) (slot j) (slot k) (slot l)) ↔
      E (ρ (d-i)) (ρ (d-j)) (ZFSet.pair (ρ (d-k)) (ρ (d-l))) := by
  simp (disch := omega) only [leT,exS,bothS,pairS,relS,prev,Nat.sub_self,now,exists_eq_left]

def dataLength (n : ℕ) :=
  ∃ d : Data, ∀ i < n, d.Valid (N i) ∧ ∀ j < n, i < j → ¬d.Related (N i) (N j)

def body (n : V) : F :=
  someF fun v => someF fun r => someF fun red => someF fun blue =>
    allF fun i => imp (mem i n)
      (both (tree v r red blue i)
        (allF fun j => imp (both (mem j n) (mem i j)) (neg (embeds v r red blue i j))))

theorem corresponds (n : ℕ) : BadLen n ↔ dataLength n := by
  change Sat 1 (fun _ => N n) (body (slot 1)) ↔ _
  simp (disch := decide) only [body,tree,embeds,mapped,meet,each,pick,orderSat,
    memS,eqS,negS,bothS,altS,iffS,exS,allS,impS,relS,Nat.reduceSub,Nat.reduceAdd,bindSet]
  change (∃ v r red blue, ∀ i ∈ N n, (Data.mk v r red blue).Valid i ∧
    ∀ j, (j ∈ N n ∧ i ∈ j) → ¬(Data.mk v r red blue).Related i j) ↔ _
  simp only [and_imp,SetCoding.forFin,SetCoding.num_mem]
  exact ⟨by rintro ⟨v,r,a,b,h⟩; exact ⟨⟨v,r,a,b⟩,h⟩,
    by rintro ⟨⟨v,r,a,b⟩,h⟩; exact ⟨v,r,a,b,h⟩⟩

end
end TreeExistence
