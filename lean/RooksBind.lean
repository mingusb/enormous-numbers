import RooksShows

namespace Rooks
open Classical
noncomputable section


variable {I : Type 4} {e : Desk I} {p q : I → Prop} {x y z : I → Card} {n m : Nat}

def Desk.add (e : Desk I) (x : I → Card) : Desk I := ⟨e.width+1,fun i => push (x i) (e.atRow i)⟩

def Desk.more (e : Desk I) : Desk (I × Card) := ⟨e.width+1,fun i => push i.2 (e.atRow i.1)⟩

theorem names.keep (u : names e x) {z} : names (e.add z) x := by
  obtain ⟨j,r,h⟩ := u
  exact ⟨j+1,Nat.succ_lt_succ r,h⟩

theorem names.still (u : names e x) : names e.more (fun i => x i.1) := by
  obtain ⟨j,r,h⟩ := u
  exact ⟨j+1,Nat.succ_lt_succ r,fun i => h i.1⟩

theorem Desk.focus (e : Desk I) (x : I → Card) : names (e.add x) x :=
  ⟨0,Nat.succ_pos _,fun _ => rfl⟩

theorem Desk.top (e : Desk I) : names e.more Prod.snd :=
  ⟨0,Nat.succ_pos _,fun _ => rfl⟩

theorem Desk.ask {t : I × Card → Prop} (a : shows e.more t n) :
    shows e (fun i => ∃ c, t (i,c)) (n+2) := by
  obtain ⟨g,b,d⟩ := a.flip
  refine ⟨.place g,?_,fun i => ?_⟩
  · rw [stock]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨g,b,rfl⟩)
  · rw [win]
    exact exists_congr fun c => (not_congr (d (i,c))).trans (by simp)

theorem Desk.restrict {t : I × Card → Prop}
    (a : shows e.more t n) (b : shows (e.add x) p m)
    (unique : ∀ i c, t (i,c) ↔ c = x i) : shows e p (max n m + 4) := by
  obtain ⟨g,b,d⟩ := b
  have r : shows e.more (fun i => win g (e.more.atRow i)) m := ⟨g,b,fun _ => Iff.rfl⟩
  apply (Desk.ask (a.both r)).change
  intro i
  constructor
  · rintro ⟨c,u,v⟩
    replace u := (unique i c).mp u
    subst c
    exact (d i).mp v
  · exact fun h => ⟨_,(unique i _).mpr rfl,(d i).mpr h⟩

def gives (e : Desk I) (x : I → Card) (n : Nat) :=
  shows e.more (fun i => i.2 = x i.1) n

theorem gives.bind (a : gives e x n) (b : shows (e.add x) p m) : shows e p (max n m+4) :=
  Desk.restrict a b (fun _ _ => Iff.rfl)

theorem gives.later (a : gives e x n) {r} (h : n ≤ r) : gives e x r :=
  shows.later a h

theorem useCard (a : gives e x n)
    (b : ∀ {f : Desk I}, (∀ {t}, names e t → names f t) → names f x → shows f p m) :
    shows e p (max n m+4) :=
  a.bind (b (fun h => h.keep) (e.focus x))

end
end Rooks
