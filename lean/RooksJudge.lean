import RooksData

namespace Rooks
open Classical
noncomputable section


variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

theorem label.pull {A : I → Type 3} (h : label e upper A n) (r : access e f a) :
    label f upper (fun j => A (a j)) n := calcAt.pull (a:=a) h r

variable {A : I → Type 3} {P : ∀ i, A i → Prop}

def Desk.over (e : Desk I) (A : I → Type 3) : Desk (Sigma A) :=
  ⟨e.width+1,fun j => push (upper.dot j.2) (e.atRow j.1)⟩

theorem Desk.point (e : Desk I) (A : I → Type 3) :
    item (e.over A) upper (fun v => v.2) 0 :=
  names.read ⟨0,Nat.succ_pos _,fun _ => rfl⟩

theorem Desk.overOld (e : Desk I) (A : I → Type 3) :
    access e (e.over A) Sigma.fst := by
  rintro t ⟨j,b,d⟩
  exact ⟨j+1,Nat.succ_lt_succ b,fun i => d i.1⟩

theorem access.over (u : access e f a) (A : I → Type 3) :
    access (e.over A) (f.over (fun j => A (a j))) (fun t => ⟨a t.1,t.2⟩) := by
  rintro t ⟨j,b,d⟩
  cases j with
  | zero => exact ⟨0,Nat.succ_pos _,fun i => d ⟨a i.1,i.2⟩⟩
  | succ j =>
    have m : j < e.width := Nat.lt_of_succ_lt_succ b
    let w : I → Card := fun i => e.atRow i j
    obtain ⟨k,r,s⟩ := u (t:=w) ⟨j,m,fun _ => rfl⟩
    exact ⟨k+1,Nat.succ_lt_succ r,fun i => (s i.1).trans (d ⟨a i.1,i.2⟩)⟩

theorem shows.some (h : label e upper A n) (u : shows (e.over A) (fun t => P t.1 t.2) m) :
    shows e (fun i => ∃ v, P i v) (max n m + 16) := by
  have a := label.isType inUpper (label.pull h (access.here e).still) e.top.read
  obtain ⟨g,r,b⟩ := u
  have z : shows e.more (fun i => win g (e.more.atRow i)) m := ⟨g,r,fun _ => Iff.rfl⟩
  apply ((Desk.ask (a.showNow.both z)).later (by omega)).change
  intro i
  constructor
  · rintro ⟨c,⟨y,d⟩,l⟩
    change A i at y
    change c = upper.dot y at d
    subst c
    exact ⟨y,(b ⟨i,y⟩).mp l⟩
  rintro ⟨y,d⟩
  exact ⟨_,⟨y,rfl⟩,(b ⟨i,y⟩).mpr d⟩

theorem query.some (h : label e upper A n) (u : query (e.over A) (fun t => P t.1 t.2) m) :
    query e (fun i => ∃ v, P i v) (max n m + 16) := by
  intro J f a d
  exact shows.some (P:=fun j => P (a j)) (label.pull h d) (u (d.over A))

theorem query.all (h : label e upper A n) (u : query (e.over A) (fun t => P t.1 t.2) m) :
    query e (fun i => ∀ v, P i v) (max n m + 18) :=
  (((query.some (P:=fun i v => ¬ P i v) h u.flip).flip).later (by omega)).change
    fun _ => by simp

theorem item.byGraph (h : label e upper A n) {r : ∀ i, A i}
    (u : query (e.over A) (fun t => t.2 = r t.1) m) :
    item e upper r (max n m+22) := by
  intro J f a d z l
  have r' := calcAt.pull h d
  have p := shows.some (P:=fun j y => y = r (a j) ∧ z j = upper.dot y)
    r' (((u.pull (d.over A)).both (calcAt.eq
      (calcAt.pull l.read (f.overOld _)) (f.point _))).showNow)
  apply (p.later (by omega)).change
  intro j
  simp

end
end Rooks
