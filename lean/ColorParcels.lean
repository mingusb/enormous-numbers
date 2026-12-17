import ColorCollect

/-! Exact zero-sum threshold for group sizes that are powers of two.
Partial packages retain all the original items, including equal entries. -/
namespace TreeColors
noncomputable section
namespace Parcels

abbrev Bag := List Nat

def fair (d : Nat) (l : Bag) := l.length = d ∧ d ∣ l.sum
def picks (d : Nat) (l : Bag) :=
  ∃ a r, l.Perm (a ++ r) ∧ fair d a

def guarantees (d k : Nat) := ∀ l : Bag, k ≤ l.length → picks d l

theorem pairable {d a b c} (x : fair d a) (y : fair d b) (z : fair d c) :
    fair (d*2) (a++b) ∨ fair (d*2) (a++c) ∨ fair (d*2) (b++c) := by
  obtain ⟨la,i,e⟩ := x
  obtain ⟨lb,j,f⟩ := y
  obtain ⟨lc,k,g⟩ := z
  have add {u v : Bag} {m n} (s : u.length=d) (t : v.length=d)
      (h : u.sum=d*m) (l : v.sum=d*n) (q : 2 ∣ m+n) : fair (d*2) (u++v) := by
    refine ⟨by rw [List.length_append,s,t];omega,?_⟩
    rw [List.sum_append,h,l,← Nat.mul_add]
    exact Nat.mul_dvd_mul_left d q
  have w : 2 ∣ i+j ∨ 2 ∣ i+k ∨ 2 ∣ j+k := by omega
  rcases w with h|h|h
  · exact .inl (add la lb e f h)
  · exact .inr (.inl (add la lc e g h))
  exact .inr (.inr (add lb lc f g h))

theorem choosePair {l : List Bag} {d} (m : 3 ≤ l.length) (e : ∀ a ∈ l, fair d a) :
    ∃ a b r, l.Perm (a::b::r) ∧ fair (d*2) (a++b) := by
  match l with
  | a::b::c::r =>
    rcases pairable (e a (by simp)) (e b (by simp)) (e c (by simp)) with h|h|h
    · exact ⟨a,b,c::r,.refl _,h⟩
    · exact ⟨a,c,b::r,.cons a (.swap ..),h⟩
    exact ⟨b,c,a::r,(List.Perm.swap b a _).trans (.cons b (.swap ..)),h⟩
  | [] | [_] | [_,_] => simp at m

theorem layer {l : List Bag} {d} (e : ∀ a ∈ l, fair d a) (k : Nat)
    (v : 2*k+1 ≤ l.length) :
    ∃ (s : List Bag) (r : Bag), s.length=k ∧ (∀ a ∈ s, fair (d*2) a) ∧
      l.flatten.Perm (s.flatten ++ r) := by
  induction k generalizing l with
  | zero => exact ⟨[],l.flatten,rfl,by simp,.refl _⟩
  | succ k ih =>
    obtain ⟨a,b,t,p,z⟩ := choosePair (by omega) e
    have le := p.length_eq
    simp only [List.length_cons] at le
    obtain ⟨s,r,m,h,g⟩ := ih (l:=t)
      (fun c q => e c (p.mem_iff.mpr (by simp [q]))) (by omega)
    refine ⟨(a++b)::s,r,by rw [List.length_cons,m],?_,p.flatten.trans ?_⟩
    · intro x w
      rcases List.mem_cons.mp w with rfl|j
      · exact z
      exact h x j
    simp only [List.flatten_cons,List.append_assoc]
    exact (g.append_left b).append_left a

theorem combine (k : Nat) {l : List Bag} {d} (e : ∀ a ∈ l, fair d a)
    (v : 2*2^k ≤ l.length+1) : picks (d*2^k) l.flatten := by
  induction k generalizing d l with
  | zero =>
    cases l with
    | nil => simp at v
    | cons x w => exact ⟨x,w.flatten,.refl _,by simpa using e x List.mem_cons_self⟩
  | succ k ih =>
    have t : 0 < 2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at v ⊢
    obtain ⟨s,r,h,q,p⟩ := layer e (2*2^k-1) (by omega)
    obtain ⟨a,u,z,y⟩ := ih q (by omega)
    refine ⟨a,u++r,p.trans ?_,?_⟩
    · rw [← List.append_assoc]
      exact z.append_right r
    rw [Nat.mul_comm (2^k),← Nat.mul_assoc]
    exact y

theorem all (k) (l : Bag) (v : 2*2^k ≤ l.length+1) : picks (2^k) l := by
  let s := l.map (fun a => [a])
  have w : ∀ a ∈ s, fair 1 a := by
    intro a g
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp g
    exact ⟨rfl,Nat.one_dvd _⟩
  have j : s.flatten=l := by
    unfold s
    clear v w
    induction l <;> simp_all only [List.map_nil,List.map_cons,List.flatten_nil,
      List.flatten_cons,List.singleton_append]
  have u := combine k w (by unfold s;rw [List.length_map];exact v)
  rwa [Nat.one_mul,j] at u

def trap (d : Nat) : Bag := List.replicate (d-1) 0 ++ List.replicate (d-1) 1

theorem counts {l : Bag} (w : ∀ x ∈ l, x = 0 ∨ x = 1) :
    l.sum = l.count 1 ∧ l.length = l.count 0+l.count 1 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih =>
    have e := ih (fun t p => w t (List.mem_cons_of_mem _ p))
    rcases w x List.mem_cons_self with rfl|rfl <;>
      simp <;> omega

theorem fails {d} (h : 0 < d) : ¬picks d (trap d) := by
  rintro ⟨a,b,p,j,t⟩
  have u : ∀ x ∈ a, x = 0 ∨ x = 1 := by
    intro x q
    have e := p.mem_iff.mpr (List.mem_append.mpr (.inl q))
    simp only [trap,List.mem_append,List.mem_replicate] at e
    exact e.elim (fun z => .inl z.2) (fun z => .inr z.2)
  have x := p.count_eq 0
  have y := p.count_eq 1
  simp [trap,List.count_append,List.count_replicate] at x y
  have m := counts u
  have s : 0 < a.sum := by omega
  have z := Nat.le_of_dvd s t
  omega

theorem sharp (k b) : guarantees (2^k) b ↔ 2*2^k ≤ b+1 := by
  constructor
  · intro e
    have l := Nat.pow_pos (by decide : 0 < 2) (n:=k)
    apply Nat.le_of_not_gt
    intro g
    exact fails l (e (trap (2^k)) (by simp [trap];omega))
  intro e l h
  exact all k l (by omega)

open Desk
def enough (f n b) := ∀ k, Spectrum f n k → guarantees (2^k) b
def price (f n) := minimum (enough f n)

theorem optimal (f n) : enough f n (price f n) ∧ ∀ b, enough f n b → price f n ≤ b := by
  obtain ⟨b,h⟩ := bounded f n
  apply minimumSpec
  refine ⟨2*2^b,?_⟩
  intro k g
  have m := Nat.pow_le_pow_right (by decide : 0 < 2) (h k g)
  exact (sharp k _).mpr (by omega)

theorem strict : Summit.Lift price := by
  intro f n _ p v l a
  have z := (sharp v _).mp ((optimal f n).1 v ⟨p,by omega,a⟩)
  have m := Nat.lt_two_pow_self (n:=v)
  omega

end Parcels

end
end TreeColors
