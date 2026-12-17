import KineticRoute

namespace Kinetic
open Classical
noncomputable section

universe u v w

theorem lookTrue {α : Sort u} [Sized α] [Code α] (P : α → Prop) (s : Signal) :
    on (look (send P) s) ↔ ∃ a, send a = s ∧ P a := by
  constructor
  · intro h
    unfold on look takeOne at h
    split at h
    · rename_i g
      have z := (choose_spec g).1
      rw [h] at z
      change has (spread (fun a => pair (send a) (flag (P a)))) (pair s (digit 1)) at z
      obtain ⟨a,e⟩ := (inSpread _ _).mp z
      exact ⟨a,(pairEq.mp e).1,(onFlag _).mp (pairEq.mp e).2⟩
    exact False.elim ((by decide : (0:Nat) ≠ 1) (digitEq.mp h))
  rintro ⟨a,rfl,w⟩
  rw [readApp]
  exact (onFlag _).mpr w

variable {ι : Sort u} {e : ι → Signal} {α : Sort v} [Code α]
    {x y : ι → α} {p q : ι → Prop} {n m k : Nat}

theorem Routed.and (a : Routed e p n) (b : Routed e q m) :
    Routed e (fun i => p i ∧ q i) (n+m+5) := a.tells.both b.tells
theorem Routed.or (a : Routed e p n) (b : Routed e q m) :
    Routed e (fun i => p i ∨ q i) (n+m+8) := a.tells.any b.tells
theorem Routed.imp (a : Routed e p n) (b : Routed e q m) :
    Routed e (fun i => p i → q i) (n+m+9) := a.tells.ifThen b.tells
theorem Routed.iff (a : Routed e p n) (b : Routed e q m) :
    Routed e (fun i => p i ↔ q i) (n+m+1) := a.tells.equiv b.tells
theorem Routed.neg (a : Routed e p n) :
    Routed e (fun i => ¬ p i) (n+1) := a.tells.neg
theorem Routed.ite [∀ i, Decidable (p i)] (a : Routed e p n)
    (b : Routed e x m) (c : Routed e y k) :
    Routed e (fun i => if p i then x i else y i) ((m+k)+2*n+33) :=
  ((Trace.switch a.tells b.trace c.trace).eq
    (y:=fun i => send (if p i then x i else y i)) (fun _ => by split <;> rfl)).grow (by omega)
theorem Routed.succ {x : ι → Nat} (a : Routed e x n) :
    Routed e (fun i => Nat.succ (x i)) (n+1) := Trace.succ a
theorem Routed.yes (e : ι → Signal) : Routed e (fun _ => True) 1 := Tells.yes _
theorem Routed.no (e : ι → Signal) : Routed e (fun _ => False) 2 := Tells.no _

theorem Routed.solve [Sized α] {P : ι → α → Prop} {x : ι → α}
    (h : Routed e P n) (a : ∀ i v, P i v ↔ x i = v) :
    Routed e x (n+8) := by
  have z := (h.trace.relay.observe (Trace.input e)).on
  apply Tells.pick (x:=fun i => send (x i)) (P:=fun i s => on (look (send (P i)) s)) z
  intro i w
  rw [lookTrue]
  constructor
  · rintro ⟨b,rfl,u⟩
    exact congrArg send ((a i b).mp u)
  intro u
  exact ⟨x i,u,(a i _).mpr rfl⟩

theorem Built.solve [Sized α] {P : α → Prop} {x : α} (h : Built P n)
    (a : ∀ v, P v ↔ x = v) : Built x (n+8) :=
  Routed.solve (P:=fun _ => P) h (fun _ => a)

theorem Built.ap {β : Sort w} [Code β] [Sized α] {f : α → β} {x : α}
    (h : Built f n) (g : Built x m) : Built (f x) (n+m+1) :=
  Routed.ap (f:=fun _ => f) (x:=fun _ => x) h g

theorem Built.transfer {a b : α} (u : Built a n) (h : a = b) : Built b n := by
  rw [← h]
  exact u

end
end Kinetic
