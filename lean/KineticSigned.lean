import KineticMatches

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Int

def encode : Int → Signal
  | .ofNat x0 => pair (digit 0) (pair (send x0) (digit 0))
  | .negSucc x0 => pair (digit 1) (pair (send x0) (digit 0))

theorem unstamp {lft rgt : Int} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | ofNat x0 =>
    cases rgt with
    | ofNat x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | negSucc x0 =>
    cases rgt with
    | negSucc x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code Int := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0, has (field Nat) x0 → has w (pair (digit 0) (pair x0 (digit 0)))) ∧
  (∀ x0, has (field Nat) x0 → has w (pair (digit 1) (pair x0 (digit 0))))

theorem correct : stable (field Int) := by
  refine ⟨?_,?_⟩
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (Int.ofNat x0b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (Int.negSucc x0b)

theorem covered : ∀ w, stable w → ∀ val : Int, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | ofNat x0 => exact p0 _ (sent x0)
  | negSucc x0 => exact p1 _ (sent x0)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h2 := (Trace.source (fun s : Signal => s)).relay
    let h3 := Trace.input (fun s : Signal => s)
    let h5 := h3.pair (Trace.zero (extend (fun s : Signal => s)))
    let h8 := (Area.nat.trace (extend (fun s : Signal => s))).inside h3
    let h14 := (h8.ifThen (h2.inside ((Trace.digit 1 (extend (fun s : Signal => s))).pair h5))).forallWire
    let h15 := ((h8.ifThen (h2.inside ((Trace.digit 0 (extend (fun s : Signal => s))).pair h5))).forallWire).both h14
    exact h15
  decide

end Paint_Int

theorem Area.sim_Int : Area Int 20000 :=
  Area.closure Paint_Int.correct Paint_Int.covered Paint_Int.check

theorem Built.sim_Int_ofNat : Built Int.ofNat 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 0 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Int_negSucc : Built Int.negSucc 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 1 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide


theorem Area.int : Area Int 20000 := Area.sim_Int

def difference (a b : Nat) : Int := (a : Int) - b

theorem differenceAll (x : Int) : ∃ a b, x = difference a b := by
  exact ⟨x.toNat,(-x).toNat,by unfold difference;omega⟩

end
end Kinetic
