import ColorWordEllis

namespace TreeColors
open Classical
noncomputable section
namespace Stone
open Maximal Alphabet

def support (p : Test) : Region := fun U => Pure U ∧ U p

theorem onSet {p : Test} {x} (t : p x) : Compact (support p) :=
  ⟨⟨point x,atWord x,t⟩,fun {_} h => h.1,fun {_} h => ⟨h.1,h.2 (fun _ a => a.2)⟩⟩

def fold (f : Word → Word) (U : Point) : Point := fun p => U (p ∘ f)

theorem imagePure {P} (p : Pure P) (f : Word → Word) : Pure (fold f P) := by
  refine ⟨?_,fun {_ _} a b => p.up a (fun _ e => b e),
    fun {_ _} a b => p.meet a b,fun a => p.either (a ∘ f)⟩
  intro q h
  obtain ⟨x,u⟩ := p.some h
  exact ⟨f x,u⟩

theorem imageMul (P Q : Point) (f : Rate) :
    fold (List.map f) (prod P Q) =
    prod (fold (List.map f) P) (fold (List.map f) Q) := by
  funext p
  simp only [fold,prod,Function.comp_def,List.map_append]

def put (a i x : Nat) := if x = a then i else x
def starts (a : Nat) : Test := fun w => Good (a+1) w ∧ ∃ l, w = a :: l

variable {a i : Nat} {P Q : Point}

theorem wordPart (a : Nat) : Part (support (Good a)) (support (Good a)) := by
  refine ⟨onSet (x:=[]) (by simp [Good]),?_⟩
  intro U V q t
  have u := q.elim id id
  exact ⟨u.1.prod t.1,u.1.up u.2 (fun _ b => t.1.up t.2 (fun _ e => join b e))⟩

theorem appendStart (p : support (starts a) P) (q : support (Good (a+1)) Q) :
    support (starts a) (prod P Q) := by
  refine ⟨p.1.prod q.1,p.1.up p.2 ?_⟩
  rintro _ ⟨h,l,rfl⟩
  exact q.1.up q.2 (fun y e => ⟨join h e,_,rfl⟩)

theorem variablePoint (p : support (Good a) P) (e : prod P P = P) :
    ∃ Q, support (starts a) Q ∧ prod Q P = Q ∧ prod Q Q = Q := by
  have letter : support (starts a) (point [a]) :=
    ⟨atWord _,fun _ t => by rw [List.mem_singleton.mp t]; omega,[],rfl⟩
  let S := translate (support (starts a)) P
  have c : Compact S := (onSet (p:=starts a) (x:=[a]) letter.2).translate p.1
  have y : ∀ {U}, S U → support (starts a) U ∧ prod U P = U := by
    rintro _ ⟨V,v,rfl⟩
    exact ⟨appendStart v ⟨p.1,p.1.up p.2 (fun _ g _ h => Nat.lt_succ_of_lt (g _ h))⟩,
      by rw [assoc,e]⟩
  have m : ∀ {U V}, S U → S V → S (prod U V) := by
    intro U V u v
    have w := (y v).1
    have t := appendStart (y u).1 ⟨w.1,w.1.up w.2 (fun _ h => h.1)⟩
    exact ⟨_,t,by rw [assoc,(y v).2]⟩
  obtain ⟨Q,q,t⟩ := idempotent c m
  exact ⟨Q,(y q).1,(y q).2,t⟩

theorem constant (p : support (Good a) P) (i) : fold (List.map (put a i)) P = P := by
  apply (imagePure p.1 _).eq p.1
  intro q e
  apply p.1.up (p.1.meet e p.2)
  intro w h
  have z : w.map (put a i) = w := by
    calc
      _ = w.map id := List.map_congr_left (fun _ m => ite_eq_right (Nat.ne_of_lt (h.2 _ m)))
      _ = w := List.map_id _
  exact (congrArg q z).mp h.1

theorem filled (p : support (starts a) P) (b : i < a) :
    support (Good a) (fold (List.map (put a i)) P) := by
  refine ⟨imagePure p.1 _,p.1.up p.2 ?_⟩
  intro w g x h
  obtain ⟨z,t,rfl⟩ := List.mem_map.mp h
  have l := g.1 z t
  unfold put
  split <;> omega

theorem absorb (a : Nat) :
    ∃ P Q, support (Good a) P ∧ support (starts a) Q ∧
      ∀ i, i < a → prod P (fold (List.map (put a i)) Q) = P ∧ prod (fold (List.map (put a i)) Q) P = fold (List.map (put a i)) Q := by
  obtain ⟨A,r,b,m⟩ := smallest (wordPart a)
  obtain ⟨P,p,e⟩ := idempotent r.1 (fun {_ _} x => r.2 (.inl x))
  obtain ⟨Q,q,d,f⟩ := variablePoint (b p) e
  refine ⟨P,Q,b p,q,?_⟩
  intro i h
  let V := fold (List.map (put a i)) Q
  have vp : prod V P = V := by
    have g := imageMul Q P (put a i)
    rw [d,constant (b p)] at g
    exact g.symm
  have v : A V := vp ▸ r.2 (.inr (filled q h)) p
  have vv : prod V V = V := (imageMul Q Q (put a i)).symm.trans (congrArg _ f)
  obtain ⟨W,_,t⟩ := m _ (rightPart r v)
    (by rintro _ ⟨_,u,rfl⟩;exact r.2 (.inl u) v) p
  refine ⟨?_,vp⟩
  change prod P V = P
  rw [← t,assoc,vv]

end Stone

end
end TreeColors
