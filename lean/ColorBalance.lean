import ColorEstimate

namespace TreeColors
noncomputable section
namespace Mix
open Vanish

def delta (w : Mass) : Column := (w.2.1-w.1,w.2.2.1-w.1,w.2.2.2-w.1)
def scale (a : Int) (v : Column) : Column := (a*v.1,a*v.2.1,a*v.2.2)

def bias (r : Nat) (x : Column) : Mass :=
  let a := 4*(r : Int)
  (a-x.1-x.2.1-x.2.2,a+x.1,a+x.2.1,a+x.2.2)
def offset (A : Matrix) (x : Column) : Column :=
  (4*x.1-A.1.1-A.2.1.1-A.2.2.1,
   4*x.2.1-A.1.2.1-A.2.1.2.1-A.2.2.2.1,
   4*x.2.2-A.1.2.2-A.2.1.2.2-A.2.2.2.2)
def encode (r : Nat) (A : Matrix) : Kernel :=
  let u := fun x => bias r (offset A x)
  (u (0,0,0),u A.1,u A.2.1,u A.2.2)

theorem flatIff (w : Mass) : flat w ↔ delta w = (0,0,0) := by
  simp only [flat,delta,Prod.mk.injEq]
  omega

theorem rowTotal (r x) : total (bias r x) = 16*(r : Int) := by
  simp only [total,bias]
  omega

theorem action (r x v) : (bias r x).1*v.1 + dot (bias r x).2 v.2 =
    4*(r : Int)*total v + dot x (delta v) := by
  simp only [dot,bias,total,delta]
  grind

theorem offs (A x w) : dot (offset A x) w =
    4 * dot x w - dot A.1 w - dot A.2.1 w - dot A.2.2 w := by
  simp only [dot,offset]
  grind

theorem zeroDot (w) : dot (0,0,0) w = 0 := by simp [dot]

theorem conserve (r A w) : total (step (encode r A) w) = 16*(r : Int)*total w := by
  simp only [total,step,encode,action,offs,zeroDot]
  grind

theorem conjugate (r A w) :
    delta (step (encode r A) w) = scale 4 (act A (delta w)) := by
  simp only [delta,step,encode,action,offs,zeroDot,scale,act,Prod.mk.injEq]
  omega

def bounded (b : Nat) (u : Column) :=
  u.1.natAbs ≤ b ∧ u.2.1.natAbs ≤ b ∧ u.2.2.natAbs ≤ b

theorem rowBound {b u} (p : u ∈ triples (integers b)) : bounded b u := by
  have m {x} (t : x ∈ integers b) : x.natAbs ≤ b := by
    obtain ⟨i,e,h⟩ := List.mem_flatMap.mp t
    have l := List.mem_range.mp e
    simp at h
    rcases h with rfl|rfl <;> omega
  obtain ⟨x,h,i⟩ := List.mem_flatMap.mp p
  obtain ⟨z,g,rfl⟩ := List.mem_map.mp i
  obtain ⟨y,t,q⟩ := List.mem_flatMap.mp g
  obtain ⟨w,f,rfl⟩ := List.mem_map.mp q
  exact ⟨m h,m t,m f⟩
theorem offsetOne {b : Nat} {a c d x : Int} (p : a.natAbs ≤ b) (q : c.natAbs ≤ b)
    (s : d.natAbs ≤ b) (t : x.natAbs ≤ b) : (4*x-a-c-d).natAbs ≤ 7*b := by omega

theorem biasFair {b u} (h : bounded (7*b) u) :
    Each (near (21*b)) (bias (21*b) u) := by
  unfold bounded at h
  simp only [Each,near,bias]
  omega


theorem rowFair {b} {A : Matrix} {x} (p : bounded b A.1) (q : bounded b A.2.1)
    (s : bounded b A.2.2) (t : bounded b x) :
    Each (near (21*b)) (bias (21*b) (offset A x)) := by
  apply biasFair
  exact ⟨offsetOne p.1 q.1 s.1 t.1,offsetOne p.2.1 q.2.1 s.2.1 t.2.1,
    offsetOne p.2.2 q.2.2 s.2.2 t.2.2⟩

theorem assemble {b x y w} (u : bounded b x) (v : bounded b y) (z : bounded b w) :
    Fair (21*b) (encode (21*b) (x,y,w)) := by
  have t : bounded b (0,0,0) := by simp [bounded]
  exact ⟨⟨rowFair (A:=(x,y,w)) u v z t,rowFair (A:=(x,y,w)) u v z u,
    rowFair (A:=(x,y,w)) u v z v,rowFair (A:=(x,y,w)) u v z z⟩,
    ⟨rowTotal _ _,rowTotal _ _,rowTotal _ _,rowTotal _ _⟩,conserve _ _⟩

theorem fairAt {b A} (h : A ∈ triples (triples (integers b))) :
    Fair (21*b) (encode (21*b) A) := by
  obtain ⟨x,hx,i⟩ := List.mem_flatMap.mp h
  obtain ⟨z,g,rfl⟩ := List.mem_map.mp i
  obtain ⟨y,t,q⟩ := List.mem_flatMap.mp g
  obtain ⟨w,f,rfl⟩ := List.mem_map.mp q
  have u := rowBound hx
  have v := rowBound t
  have z := rowBound f
  exact assemble u v z

theorem fair {n A} (h : A ∈ menu n) : Fair (radius n) (encode (radius n) A) :=
  fairAt (b:=cap n) h

theorem product (r : Nat) (ms : List Matrix) (v : Mass) :
    delta (evolve (ms.map (encode r)) v) =
      scale (4^ms.length) (applyAll ms (delta v)) := by
  induction ms with
  | nil => simp [evolve,applyAll,scale]
  | cons m ms ih =>
    change delta (step (encode r m) (evolve (ms.map (encode r)) v)) =
      scale _ (act m (applyAll ms (delta v)))
    rw [conjugate,ih,List.length_cons,Int.pow_succ]
    generalize applyAll ms (delta v) = t
    generalize (4 : Int)^ms.length = f
    simp only [scale,act,dot,Prod.mk.injEq]
    grind

theorem exactMix (r : Nat) (ms : List Matrix) :
    (∀ v, flat (evolve (ms.map (encode r)) v)) ↔
    (∀ w, applyAll ms w = (0,0,0)) := by
  simp only [flatIff,product]
  constructor
  · intro h w
    have q := h (0,w)
    rw [show delta (0,w) = w by simp [delta]] at q
    have t : (4 : Int)^ms.length ≠ 0 := Int.pow_ne_zero (by decide : (4 : Int) ≠ 0)
    simpa [scale,Int.mul_eq_zero,t,Prod.ext_iff] using q
  intro h v
  rw [h]
  simp [scale]

end Mix

end
end TreeColors
