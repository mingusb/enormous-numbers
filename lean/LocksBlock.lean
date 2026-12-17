import LocksRare
import LocksBound
import ColorLocks

/-! A finite authorization containing every swap through a prescribed
threshold. The construction is valid for any threshold encoded by
a binary game, without a monotonicity condition on its values. -/
namespace Locks
open Classical
noncomputable section

set_option maxRecDepth 4096
open Distances (pattern rare)

def block (f : Nat → Nat) (i j : Nat) :=
  ∃ d, rare pattern d ∧ i ≤ f (d+1) ∧ j ≤ f (d+1)

theorem blockLocal (f : Nat → Nat) : ∃ k, localTo (block f) k := by
  obtain ⟨u,h⟩ := Distances.cut
  obtain ⟨k,t⟩ := Distances.finiteRange (fun j => f (j+1)) u
  refine ⟨k,?_⟩
  rintro i j ⟨d,r,a,b⟩
  have e := t d (h d r)
  exact ⟨Nat.lt_of_le_of_lt a e,Nat.lt_of_le_of_lt b e⟩

abbrev Input := ULift.{5} (Nat × Nat)
def input (i : Input) := (natural i.down.1).pair (natural i.down.2)

theorem extract {n} {g : Gate} (a : answers input (fun i => g i.down.1 i.down.2) n)
    (u : n+3 ≤ budget) : g ∈ authorizations := by
  obtain ⟨r,d,h⟩ := a
  have t := (leftRule.rev.seq (d.inter rightRule)).raise (m:=budget) (by omega)
  refine List.mem_map.mpr ⟨_,t,?_⟩
  funext i j
  apply propext
  constructor
  · rintro ⟨v,⟨a,rfl⟩,b,c⟩
    obtain ⟨w,q⟩ := c
    have e := (Object.pair.inj q).2
    subst a
    exact (h (ULift.up (i,j)) _).mp b
  intro w
  exact ⟨_,⟨_,rfl⟩,(h (ULift.up (i,j)) _).mpr w,_,rfl⟩

def expense := observation + 8*Rooks.rounds + 64

theorem within : expense+3 ≤ budget := by decide

theorem admitted {f : Nat → Nat} (q : Spectrum.binary (fun i j => i ≤ f (j+1))) :
    block f ∈ authorizations := by
  apply extract _ within
  have a := ((computes.self input).left).shift natural
  have b := ((computes.self input).right).shift natural
  have c := current input natural
  have d := c.raise (show 0 ≤ 2 by decide)
  have l := (rarity c).and ((readBinary q a d).and (readBinary q b d))
  exact (natDomain.some (P:=fun (z : Input) t =>
    rare pattern t ∧ z.down.1 ≤ f (t+1) ∧ z.down.2 ≤ f (t+1)) l).raise
      (by unfold expense; omega)

theorem fullBlock {f : Nat → Nat} (q : Spectrum.binary (fun i j => i ≤ f (j+1))) {d}
    (u : rare pattern d) : complete authorizations (f (d+1) + 1) :=
  fun _ _ i j => ⟨block f,admitted q,blockLocal f,d,u,Nat.le_of_lt_succ i,Nat.le_of_lt_succ j⟩

theorem groupBound {f : Nat → Nat} (q : Spectrum.binary (fun i j => i ≤ f (j+1))) :
    ∃ n, Distances.palette ≤ n ∧ factorial (f n+1) ≤ total := by
  obtain ⟨d,t,u⟩ := wide
  exact ⟨_,u,lower (fullBlock q t)⟩

end
end Locks
