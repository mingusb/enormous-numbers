import ColorPromotion

/-! Perimeter on the square lattice. An edge list must cover every
exposed edge, including the edges of holes and disconnected components. -/
namespace TreeColors
noncomputable section
namespace Pasture

abbrev Cell := Nat × Nat
abbrev Grid := Nat → Nat → Prop

def room (S : Grid) (m : Nat) :=
  ∃ z : Nat → Cell, (∀ i, i < m → S (z i).1 (z i).2) ∧
    ∀ i j, i < m → j < m → z i = z j → i = j

def edges (S : Grid) (lo hi : List Cell) :=
  ∀ x y, S x y →
    ((y = 0 ∨ ¬S x (y-1)) → (x,y) ∈ lo) ∧
    ((¬S x (y+1)) → (x,y) ∈ hi)

def fenced (m k : Nat) :=
  ∃ (S : Grid) (b : Nat) (l r u v : List Cell),
    (∀ x y, S x y → x ≤ b ∧ y ≤ b) ∧ room S m ∧
    edges S l r ∧ edges (fun x y => S y x) u v ∧
    l.length + r.length + u.length + v.length ≤ k

def cap (k : Nat) := (k/4)*((k/2+1)/2)

theorem ends {S b l r} (bd : ∀ x y, S x y → y ≤ b)
    (e : edges S l r) {x y} (z : S x y) :
    x ∈ l.map Prod.fst ∧ x ∈ r.map Prod.fst := by
  have a := minimumSpec (P:=S x) ⟨y,z⟩
  have w := hasPeak (P:=S x) (bd x) ⟨y,z⟩
  refine ⟨List.mem_map.mpr ⟨(x,_),(e x _ a.1).1 ?_,rfl⟩,
    List.mem_map.mpr ⟨(x,_),(e x _ w.1).2 ?_,rfl⟩⟩
  · by_cases h : minimum (S x) = 0
    · exact .inl h
    right
    intro h'
    have := a.2 _ h'
    omega
  intro h
  have := w.2 _ h
  omega

theorem area {S m} (p : room S m) {a b : List Nat}
    (g : ∀ x y, S x y → x ∈ a ∧ y ∈ b) :
    m ≤ a.length * b.length := by
  obtain ⟨z,q,r⟩ := p
  have nd : ((List.range m).map z).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    exact fun u v l h => Nat.ne_of_lt l (r _ _ (List.mem_range.mp u) (List.mem_range.mp v) h)
  have count (t : List Nat) :
      (t.flatMap fun i => b.map (Prod.mk i)).length = t.length*b.length := by
    induction t with
    | nil => simp
    | cons x t ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  have sub : (List.range m).map z ⊆ a.flatMap (fun i => b.map (Prod.mk i)) := by
    intro c h
    obtain ⟨i,j,rfl⟩ := List.mem_map.mp h
    have d := g _ _ (q i (List.mem_range.mp j))
    exact List.mem_flatMap.mpr ⟨_,d.1,List.mem_map.mpr ⟨_,d.2,rfl⟩⟩
  have n := nd.length_le_of_subset sub
  rwa [List.length_map,List.length_range,count] at n

theorem balance {a b p q : Nat} (l : a+b ≤ p+q) (h : a ≤ p) (s : p ≤ q) :
    a*b ≤ p*q := by
  have j := Nat.mul_le_mul_left a (by omega : b ≤ q+(p-a))
  rw [Nat.mul_add] at j
  have t := Nat.mul_le_mul_right (p-a) (Nat.le_trans h s)
  rw [Nat.mul_comm q,Nat.sub_mul] at t
  have g := Nat.mul_le_mul_right q h
  omega

theorem square {a b k : Nat} (l : 2*(a+b) ≤ k) : a*b ≤ cap k := by
  unfold cap
  by_cases s : a ≤ k/4
  · exact balance (by omega) s (by omega)
  rw [Nat.mul_comm a]
  exact balance (by omega) (by omega) (by omega)

theorem upper {m k} (p : fenced m k) : m ≤ cap k := by
  obtain ⟨S,b,l,r,u,v,h,a,e,f,j⟩ := p
  let A := if l.length ≤ r.length then l else r
  let B := if u.length ≤ v.length then u else v
  have c : m ≤ (A.map Prod.fst).length*(B.map Prod.fst).length := by
    apply area a
    intro x y w
    have i := ends (fun x y z => (h x y z).2) e w
    have k := ends (fun x y z => (h y x z).1) f (x:=y) (y:=x) w
    constructor
    · unfold A;split <;> simp_all only
    · unfold B;split <;> simp_all only
  rw [List.length_map,List.length_map] at c
  apply Nat.le_trans c (square _)
  unfold A B
  split <;> split <;> omega

def box (w h : Nat) : Grid := fun x y => x < w ∧ y < h
def rim (w y : Nat) := (List.range w).map (fun x => (x,y))

theorem walls (w h) : edges (box w h) (rim w 0) (rim w (h-1)) := by
  rintro x y ⟨a,b⟩
  constructor
  · intro d
    have u : y = 0 := d.elim id (fun z => False.elim (z ⟨a,by omega⟩))
    exact List.mem_map.mpr ⟨x,List.mem_range.mpr a,by rw [u]⟩
  intro d
  have u : y = h-1 := by
    have z : ¬y+1 < h := fun p => d ⟨a,p⟩
    omega
  exact List.mem_map.mpr ⟨x,List.mem_range.mpr a,by rw [u]⟩

theorem rectangle {m w h} (a : m ≤ w*h) : room (box w h) m := by
  refine ⟨fun i => (i%w,i/w),?_,?_⟩
  · intro i x
    have q := Nat.lt_of_lt_of_le x a
    have p := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt q)
    exact ⟨Nat.mod_lt _ p,(Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.mul_comm];exact q)⟩
  intro i j _ _ e
  have z := Prod.mk.inj e
  have g := Nat.div_add_mod i w
  rw [z.1,z.2,Nat.div_add_mod] at g
  exact g.symm

theorem build {m k} (t : m ≤ cap k) : fenced m k := by
  let w := k/4
  let h := (k/2+1)/2
  refine ⟨box w h,k,rim w 0,rim w (h-1),rim h 0,rim h (w-1),?_,
    rectangle t,walls _ _,?_,?_⟩
  · rintro x y ⟨l,r⟩
    unfold w at l
    unfold h at r
    omega
  · have e : (fun x y => box w h y x) = box h w := by
      funext x y
      exact propext And.comm
    rw [e]
    exact walls h w
  simp only [rim,List.length_map,List.length_range,w,h]
  omega

theorem best {m k} : fenced m k ↔ m ≤ cap k := ⟨upper,build⟩

open Desk

def enough (f n k) := ∀ m, Spectrum f n m → fenced m k
def price (f n) := minimum (enough f n)

theorem possible (f n) : enough f n (price f n) ∧ ∀ j, enough f n j → price f n ≤ j := by
  obtain ⟨w,h⟩ := bounded f n
  apply minimumSpec
  refine ⟨4*(w+1),?_⟩
  intro m p
  apply build
  unfold cap
  apply Nat.le_trans (h m p)
  exact Nat.le_trans (by omega : w ≤ 4*(w+1)/4)
    (Nat.le_mul_of_pos_right _ (by omega))

end Pasture

namespace Desk
open Cmd

theorem plusK (k x) : repeatOp Nat.succ k x = x+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatOp,ih];rfl

theorem timesTwo (f x) : Solves f (raise inc) x (x*2) := by
  rw [show x*2 = x+x by omega,← plusK]
  exact .seq .dup (.seq (cycling (p:=inc) (g:=Nat.succ) (fun _ => .inc) x x) .del)

theorem largeArea {f n p v} (h : 256 ≤ n) (l : depth p ≤ n) (s : Solves f p n v) :
    ∃ m, Spectrum f n m ∧ v*v < m := by
  let q := raise (raise inc)
  let y := v+1
  let grow := fun a : Nat => a*2
  have z : depth q ≤ 256 := by decide
  have a : Solves f q y (repeatOp grow y y) :=
    .seq .dup (.seq (cycling (g:=grow) (timesTwo f) y y) .del)
  refine ⟨_,⟨.seq (.seq p inc) q,by simp only [depth];omega,.seq (.seq s .inc) a⟩,?_⟩
  have r (k) : repeatOp grow k y = y*2^k := by
    induction k with
    | zero => simp [repeatOp]
    | succ k ih => rw [repeatOp,ih,Nat.pow_succ,← Nat.mul_assoc]
  rw [r]
  have b := Nat.lt_two_pow_self (n:=y)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left v (by omega : v ≤ 2^y))
    (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

end Desk

namespace Pasture
open Desk

theorem strict : Summit.Lift price := by
  intro f n h p v l s
  obtain ⟨m,a,z⟩ := largeArea h l s
  have q := upper ((possible f n).1 m a)
  apply Nat.lt_of_not_ge
  intro u
  unfold cap at q
  exact Nat.not_le_of_gt z (Nat.le_trans q (Nat.mul_le_mul (by omega) (by omega)))

end Pasture

end
end TreeColors
