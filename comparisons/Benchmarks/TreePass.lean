import TreeCheck
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

def capAt (n i t : Nat) := if t=0 then i else if t ≤ n then 2 else t-n-2
def layout (n k : Nat) := capAt n ((k-n)/width n) ((k-n)%width n)

theorem layoutAt {n i t : Nat} (h : t < width n) : layout n (loc n i + t) = capAt n i t := by
  have e : loc n i + t - n = t + i*width n := by unfold loc; omega
  rw [layout,e,Nat.add_mul_div_right _ _ (by unfold width;omega),Nat.div_eq_of_lt h,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

theorem layoutSize (n i : Nat) : layout n (loc n i) = i :=
  layoutAt (n:=n) (i:=i) (t:=0) (by unfold width;omega)

theorem layoutColor {n i u : Nat} (h : u<n) : hue (layout n) (loc n i) u = 2 := by
  rw [hue,Nat.add_assoc,layoutAt (by unfold width;omega)]
  unfold capAt; split
  · omega
  · split <;> omega

theorem layoutParent {n i u : Nat} (h : u<n) : dad n (layout n) (loc n i) u = u-1 := by
  rw [dad,Nat.add_assoc (loc n i) n u,Nat.add_assoc,layoutAt (by unfold width;omega)]
  unfold capAt; split
  · omega
  · split <;> omega

theorem format (n : Nat) : Format n (layout n) :=
  ⟨fun i _ => layoutSize n i,fun i _ _ l => layoutColor l,fun i _ _ l => layoutParent l⟩

structure Stage (n : Nat) (z : RAM) : Prop where
  ready : Ready z
  size : z.n=n
  wide : z.d=width n
  endAt : z.l=limit n

structure WithData (n : Nat) (d : Mem) (z : RAM)  : Prop extends Stage n z where
  caps : Same (cap z.mem) (layout n) n (limit n)
  digits : Same (dig z.mem) d n (limit n)

structure Mapped (n : Nat) (d : Mem) (i j : Nat) (z : RAM) : Prop extends WithData n d z where
  src : z.i=i
  dst : z.j=j
  len : z.m=dim d i
  digitsOK : Counter (fun _ => d j) 0 (dim d i) z

variable {n i j : Nat} {z y : RAM} {d g : Mem}

theorem Mapped.keep (a : Mapped n d i j z) (t : Steady z y) : Mapped n d i j y := by
  refine ⟨⟨⟨t.ready,t.n.trans a.size,t.d.trans a.wide,t.l.trans a.endAt⟩,?_,?_⟩,
    t.i.trans a.src,t.j.trans a.dst,t.m.trans a.len,?_⟩
  · rw [t.mem];exact a.caps
  · rw [t.mem];exact a.digits
  · exact ⟨by rw [t.mem];exact a.digitsOK.sizes,by rw [t.mem];exact a.digitsOK.valid⟩

theorem Mapped.targetBound (b : Record n j d) (m : Mapped n d i j z) {u : Nat} (l : u < dim d i) :
    dig z.mem u < n := Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (m.digitsOK.valid _ (Nat.zero_le _) l)) b.size

theorem Mapped.ok (a : Record n i d) (b : Record n j d) (m : Mapped n d i j z) :
    DataOK z := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [m.src,m.dst,m.size,m.len]
  · exact a.dadOK m.digits
  · exact b.dadOK m.digits
  · exact a.size
  · exact fun u hu => m.targetBound b hu

theorem passSame (a : Record n i d) (b : Record n j d) (m : Mapped n d i j z)
    (eq : Same (dig z.mem) g 0 (dim d i)) :
    (∀ u, u<z.m → vertex z u) ↔ Pass n d i j g := by
  simp only [vertex,Pass,ColorAt,MeetAt,m.len,m.src,m.dst,m.size]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  have q := m.targetBound b hu
  have pu := Nat.lt_of_lt_of_le hu a.size
  have E := eq u (Nat.zero_le _) hu
  rw [a.colorEq m.digits pu,b.colorEq m.digits q,E]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  have pv := Nat.lt_trans hv pu
  have lo := Nat.lt_trans hv hu
  have gv := m.targetBound b lo
  have k := eq v (Nat.zero_le _) lo
  have sm := joint_bound (dad n d i) hu lo
  rw [a.jointEq m.digits pu pv,eq _ (Nat.zero_le _) sm,←E,b.jointEq m.digits q gv,k]

theorem tryMap (a : Record n i d) (b : Record n j d) (m : Mapped n d i j z) :
    (Pass n d i j (dig z.mem) ∧ ∃ y, Run 72 z 147 y ∧ Mapped n d i j y) ∨
    ((∀ g, Fits (fun _ => d j) g 0 (dim d i) → Same (dig z.mem) g 0 (dim d i) →
      ¬ Pass n d i j g) ∧
      ∃ y, Run 72 z 129 y ∧ Mapped n d i j y ∧ Same (dig y.mem) (dig z.mem) 0 (dim d i)) := by
  let w := {z with a:=0,u:=z.m}
  have first : Run 72 z 74 w := by
    refine Run.trans ((add_m _).normal (p:=72) rfl (by decide) (by decide)) ?_
    simp only [w,m.ready.2,Nat.zero_add]
    exact (put_u _).normal (p:=73) rfl (by decide) (by decide)
  have s : Steady z w := ⟨⟨m.ready.1,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rcases loopU w s.ready ((m.ok a b).keep s) (Nat.le_refl _) with
      ⟨yes,t,u,k⟩ | ⟨no,t,u,k⟩
  · exact .inl ⟨(passSame a b m (fun _ _ _ => rfl)).mp yes,t,first.trans u,m.keep (s.trans k)⟩
  · exact .inr ⟨fun g _ eq p => no ((passSame a b m eq).mpr p),
      t,first.trans u,m.keep (s.trans k),fun _ _ _ => by rw [(s.trans k).mem]⟩

end Ops
#print axioms Ops.passSame
#print axioms Ops.tryMap

end TreeTape
