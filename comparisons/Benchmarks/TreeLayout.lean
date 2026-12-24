import TreeEnumeration
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

def width (n : Nat) := n+n+1
def loc (n i : Nat) := n+i*width n
def limit (n : Nat) := loc n n
theorem loc_s (n i : Nat) : loc n (i+1) = loc n i + width n := by
  simp [loc,Nat.succ_mul,Nat.add_assoc]
theorem loc_le {i j : Nat} (n : Nat) (h : i ≤ j) : loc n i ≤ loc n j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem loc_lt {i j : Nat} (n : Nat) (h : i < j) : loc n i < loc n j :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos _)) _
theorem loc_first (n i : Nat) : n ≤ loc n i := Nat.le_add_right _ _
theorem loc_end {n i : Nat} (h : i < n) : loc n i + width n ≤ limit n := by
  rw [←loc_s]; exact loc_le _ h

def hue (f : Mem) (i u : Nat) := f (i+u+1)
def dad (n : Nat) (f : Mem) (i u : Nat) := f (i+n+u+1)
def dim (f : Mem) (i : Nat) := f i+1

structure Format (n : Nat) (c : Mem) : Prop where
  size : ∀ i, i<n → c (loc n i) = i
  color : ∀ i, i<n → ∀ u, u<n → hue c (loc n i) u = 2
  parent : ∀ i, i<n → ∀ u, u<n → dad n c (loc n i) u = u-1

structure Legal (n : Nat) (d : Mem) : Prop where
  size : ∀ i, i<n → d (loc n i) ≤ i
  color : ∀ i, i<n → ∀ u, u<n → hue d (loc n i) u ≤ 2
  parent : ∀ i, i<n → parentOK (dad n d (loc n i)) n

theorem permitted {n : Nat} {d c : Mem} (fs : Format n c) (ok : Fits c d n (limit n)) : Legal n d := by
  constructor
  · intro i l
    have a := loc_end l
    apply Nat.le_trans _ (Nat.le_of_eq (fs.size i l))
    exact ok (loc n i) (loc_first n i) (by unfold width at a;omega)
  · intro i l u k
    have a := loc_end l
    have b := loc_first n i
    unfold width at a
    rw [← fs.color i l u k]
    exact ok (loc n i+u+1) (by omega) (by omega)
  · intro i l u lo hi
    have a := loc_end l
    have b := loc_first n i
    unfold width at a
    have t := ok (loc n i+n+u+1) (by omega) (by omega)
    change dad n d (loc n i) u ≤ dad n c (loc n i) u at t
    rw [fs.parent i l u hi] at t
    omega

def ColorAt (d : Mem) (i j : Nat) (g : Mem) (u : Nat) := hue d i u = hue d j (g u)
def MeetAt (n : Nat) (d : Mem) (i j : Nat) (g : Mem) (u v : Nat) :=
  g v ≠ g u ∧ g (joint (dad n d i) u v) = joint (dad n d j) (g u) (g v)
def Pass (n : Nat) (d : Mem) (i j : Nat) (g : Mem) :=
  ∀ u, u < dim d i → ColorAt d i j g u ∧ ∀ v, v<u → MeetAt n d i j g u v
def HasMap (n : Nat) (d : Mem) (i j : Nat) :=
  Found (fun _ => d j) 0 (dim d i) (Pass n d i j)
def Avoids (n : Nat) (d : Mem) :=
  ∀ i j, i<j → j<n → ¬HasMap n d (loc n i) (loc n j)

theorem joint_bound (p : Mem) {a b m : Nat} (x : a<m) (y : b<m) : joint p a b < m := by
  rw [joint]
  split
  · exact x
  split
  · have h := up_lt p (x:=a) (by omega)
    exact joint_bound p (by omega) y
  · have h := up_lt p (x:=b) (by omega)
    exact joint_bound p x (by omega)
termination_by a+b
decreasing_by all_goals omega

theorem joint_congr {p q : Mem} {m : Nat} (e : ∀ i, i<m → p i=q i)
    {x y : Nat} (u : x<m) (v : y<m) : joint p x y = joint q x y := by
  rw [joint.eq_1 p x y,joint.eq_1 q x y]
  split
  · rfl
  split
  · have h := up_lt p (x:=x) (by omega)
    have t : up p x = up q x := by unfold up;rw [e _ u]
    rw [←t]
    exact joint_congr e (by omega) v
  · have h := up_lt p (x:=y) (by omega)
    have t : up p y = up q y := by unfold up;rw [e _ v]
    rw [←t]
    exact joint_congr e u (by omega)
termination_by x+y
decreasing_by all_goals omega

structure Record (n i : Nat) (d : Mem) : Prop where
  lo : n ≤ i
  hi : i + width n ≤ limit n
  size : dim d i ≤ n
  parent : parentOK (dad n d i) n

theorem Legal.record {n i : Nat} {d : Mem} (k : Legal n d) (h : i<n) : Record n (loc n i) d :=
  ⟨loc_first _ _,loc_end h,Nat.le_trans (Nat.succ_le_succ (k.size i h)) h,k.parent _ h⟩

namespace Record
variable {n i : Nat} {d g : Mem} (r : Record n i d) (s : Same g d n (limit n))
include r s
theorem sizeEq : g i = d i := by
  have u := r.hi
  unfold width at u
  exact s _ r.lo (by omega)
theorem colorEq {x : Nat} (a : x < n) : hue g i x = hue d i x := by
  have u := r.hi
  have l := r.lo
  unfold width at u
  exact s (i+x+1) (by omega) (by omega)
theorem dadEq {x : Nat} (a : x < n) : dad n g i x = dad n d i x := by
  have u := r.hi
  have l := r.lo
  unfold width at u
  exact s (i+n+x+1) (by omega) (by omega)
theorem dadOK : parentOK (dad n g i) n := by
  intro x a k; rw [r.dadEq s k]; exact r.parent _ a k
theorem jointEq {x y : Nat} (a : x<n) (b : y<n) :
    joint (dad n g i) x y = joint (dad n d i) x y :=
  joint_congr (m:=n) (fun _ k => r.dadEq s k) a b
end Record

end Ops
#print axioms Ops.permitted
#print axioms Ops.joint_congr
#print axioms Ops.Record.jointEq

end TreeTape
