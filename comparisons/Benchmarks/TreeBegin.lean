import TreeInitialize
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

open BoardTransfer.Frame
theorem goBlank {q p : Q} {y : Bool} (h : move q false = rt p y) (w : Word) :
    Goes (framed q w zeros) (framed p (y::w) zeros) := by
  have g := goR h w zeros
  rw [blank] at g
  exact g
def startFile : RAM := {}
theorem tapeStart : Goes ⟨.boot 0,zeros,zeros⟩ (pos 0 [] (startFile.raw zeros)) := by
  let x := seedBits.take 59
  have c : Clean x := by
    change Safe (seedBits.take 59).reverse 0
    repeat first | apply Safe.nil | apply Safe.bit | apply Safe.gap | decide
  have t := retBack c (true ∷ zeros)
  rw [List.reverse_reverse] at t
  have init : x ◃ true ∷ zeros = row 0 ◃ rows [] ◃ false ∷ (startFile.raw zeros) := by
    change x ◃ true ∷ zeros = x ◃ true ∷ false ∷ zeros
    rw [blank]
  rw [init] at t
  have s := t.trans (scanStart 0 (by decide) _)
  have seek := (goL (q:=.boot 59) (x:=false) (p:=.back 0) (y:=true) rfl x.reverse zeros).trans s
  rw [blank] at seek
  change Goes (framed (.boot 0) [] zeros) _
  refine (goBlank (q:=.boot 0) (p:=.boot 1) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 1) (p:=.boot 2) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 2) (p:=.boot 3) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 3) (p:=.boot 4) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 4) (p:=.boot 5) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 5) (p:=.boot 6) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 6) (p:=.boot 7) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 7) (p:=.boot 8) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 8) (p:=.boot 9) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 9) (p:=.boot 10) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 10) (p:=.boot 11) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 11) (p:=.boot 12) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 12) (p:=.boot 13) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 13) (p:=.boot 14) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 14) (p:=.boot 15) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 15) (p:=.boot 16) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 16) (p:=.boot 17) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 17) (p:=.boot 18) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 18) (p:=.boot 19) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 19) (p:=.boot 20) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 20) (p:=.boot 21) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 21) (p:=.boot 22) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 22) (p:=.boot 23) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 23) (p:=.boot 24) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 24) (p:=.boot 25) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 25) (p:=.boot 26) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 26) (p:=.boot 27) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 27) (p:=.boot 28) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 28) (p:=.boot 29) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 29) (p:=.boot 30) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 30) (p:=.boot 31) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 31) (p:=.boot 32) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 32) (p:=.boot 33) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 33) (p:=.boot 34) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 34) (p:=.boot 35) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 35) (p:=.boot 36) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 36) (p:=.boot 37) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 37) (p:=.boot 38) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 38) (p:=.boot 39) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 39) (p:=.boot 40) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 40) (p:=.boot 41) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 41) (p:=.boot 42) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 42) (p:=.boot 43) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 43) (p:=.boot 44) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 44) (p:=.boot 45) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 45) (p:=.boot 46) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 46) (p:=.boot 47) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 47) (p:=.boot 48) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 48) (p:=.boot 49) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 49) (p:=.boot 50) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 50) (p:=.boot 51) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 51) (p:=.boot 52) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 52) (p:=.boot 53) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 53) (p:=.boot 54) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 54) (p:=.boot 55) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 55) (p:=.boot 56) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 56) (p:=.boot 57) (y:=true) rfl _).trans ?_
  refine (goBlank (q:=.boot 57) (p:=.boot 58) (y:=false) rfl _).trans ?_
  refine (goBlank (q:=.boot 58) (p:=.boot 59) (y:=false) rfl _).trans ?_
  exact seek

def Begun (z : RAM) := ∃ t r, z.n ≤ t ∧ Tail z.mem (z.c+1) r ∧ At t (pos 0 [] (z.raw r))

theorem first : Begun startFile := by
  obtain ⟨u,_,a⟩ := tapeStart.forward initial
  exact ⟨u,zeros,Nat.zero_le _,.blank (fun _ _ => rfl),a⟩

theorem takesTime (z : RAM) (h : Ready z) (a : Begun z) {u b : Nat}
    (all : ∀ n, 0<n → n ≤ u → Successful n)
    (bound : ∀ n, Successful n → n ≤ b) : BBB 1000 > u := by
  obtain ⟨t,r,le,tail,atZ⟩ := a
  rcases completeStage z h with ⟨ok,y,g,c⟩|⟨no,y,g,c⟩
  · obtain ⟨s,h',m⟩ := g [] r tail
    obtain ⟨v,k,atY⟩ := m.forward atZ
    have e := c.size
    have root : Begun y := ⟨v,s,by omega,h',atY⟩
    have max := bound _ ok
    exact takesTime y c.ready root all bound
  · have endN : u ≤ z.n := Nat.le_of_not_gt fun lt => no (all _ (Nat.succ_pos _) lt)
    obtain ⟨s,_,m⟩ := g [] r tail
    have stop := goHalt (p:=153) rfl (rows [] ◃ false ∷ (y.raw s))
    obtain ⟨v,k,atY⟩ := (m.trans stop).forward atZ
    exact Nat.lt_trans (by omega : u < v) (finish atY)
termination_by b-z.n
decreasing_by omega

theorem beats {u b : Nat} (all : ∀ n, 0<n → n≤u → Successful n)
    (bound : ∀ n, Successful n → n ≤ b) : BBB 1000 > u :=
  takesTime startFile ⟨⟨rfl,rfl⟩,rfl⟩ first all bound

end Ops
#print axioms Ops.beats

end TreeTape
