import RooksJudge

namespace Rooks
open Classical
noncomputable section


variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

variable {A B : I → Type 3}

theorem item.pull {r : ∀ i, A i} (h : item e upper r n) (u : access e f a) :
    item f upper (fun j => r (a j)) n := calcAt.pull (a:=a) h u

theorem item.left {v : ∀ i, A i × B i} (r : item e upper v k)
    (b : label e upper A n) (c : label e upper B m) :
    item e upper (fun i => (v i).1) (max (max n m) k+54) := by
  apply calcAt.later
  · apply item.byGraph b
    have ea := e.overOld A
    let f := e.over A
    let C := fun i : Sigma A => B i.1
    have eb := f.overOld C
    have d := item.pair inUpper (item.pull (e.point A) eb) (f.point C)
    have s := item.test inUpper d (item.pull r (ea.comb eb))
    apply (query.some (P:=fun (j : Sigma A) t => (j.2,t) = v j.1)
      (label.pull c ea) s).change
    intro j
    constructor
    · rintro ⟨_,h⟩
      exact congrArg Prod.fst h
    exact fun h => ⟨(v j.1).2,Prod.ext h rfl⟩
  omega

theorem item.right {v : ∀ i, A i × B i} (r : item e upper v k)
    (b : label e upper A n) (c : label e upper B m) :
    item e upper (fun i => (v i).2) (max (max n m) k+54) := by
  apply calcAt.later
  · apply item.byGraph c
    have ea := e.overOld B
    let f := e.over B
    let C := fun i : Sigma B => A i.1
    have eb := f.overOld C
    have d := item.pair inUpper (f.point C) (item.pull (e.point B) eb)
    have s := item.test inUpper d (item.pull r (ea.comb eb))
    apply (query.some (P:=fun (j : Sigma B) t => (t,j.2) = v j.1)
      (label.pull b ea) s).change
    intro j
    constructor
    · rintro ⟨_,h⟩
      exact congrArg Prod.snd h
    exact fun h => ⟨(v j.1).1,Prod.ext rfl h⟩
  omega

theorem item.lambda {g : ∀ i, A i → B i} (b : label e upper A n) (c : label e upper B m)
    (d : item (e.over A) upper (fun i => g i.1 i.2) k) :
    item e upper g (max (max n m) k+60) := by
  apply calcAt.later
  · apply item.byGraph (label.map inUpper b c)
    let F := fun i => A i → B i
    let f := e.over F
    let C := fun i : Sigma F => A i.1
    have ea := e.overOld F
    have eb := f.overOld C
    have v := item.apply inUpper (item.pull (e.point F) eb) (f.point C)
      (label.pull c (ea.comb eb))
    have x := item.pull d (ea.over A)
    have s := item.test inUpper v x
    apply (query.all (P:=fun (j : Sigma F) t => j.2 t = g j.1 t)
      (label.pull b ea) s).change
    exact fun _ => ⟨fun h => funext h,fun h => congrFun h⟩
  omega

end
end Rooks
