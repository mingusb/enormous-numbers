import ColorArboretum

/-! A single function exposes countably many numerical rules. A client
can choose a different rule and argument after seeing each preceding reply. -/
namespace TreeColors
open Classical
noncomputable section
namespace Exchange
open Desk

def code (p : Cmd) := Alphabet.pair (depth p) ((pool (depth p)).idxOf p)
def address (p : Cmd) (x : Nat) := 2*Alphabet.pair (code p) x+1

theorem uniqueCode {p q} (h : code p = code q) : p = q := by
  obtain ⟨a,b⟩ := Alphabet.pairInj h
  rw [a] at b
  have l := List.idxOf_lt_length_iff.mpr (covers (Nat.le_refl (depth p)))
  rw [a] at l
  have g := List.idxOf_lt_length_iff.mpr (covers (Nat.le_refl (depth q)))
  have eq := congrArg (fun i => (pool (depth q))[i]?) b
  simp only [List.getElem?_eq_getElem l,List.getElem?_eq_getElem g,
    List.getElem_idxOf] at eq
  exact Option.some.inj eq

theorem uniqueAddress {p q x y} (e : address p x = address q y) :
    p = q ∧ x = y := by
  unfold address at e
  obtain ⟨u,g⟩ := Alphabet.pairInj (show Alphabet.pair (code p) x = Alphabet.pair (code q) y
    by omega)
  exact ⟨uniqueCode u,g⟩

def hub (f : Rate) (R : Cmd → Rate) (i : Nat) :=
  if i%2=0 then f (i/2)
  else if a : ∃ u : Cmd × Nat, address u.1 u.2 = i then
    R (choose a).1 (choose a).2
  else 0

theorem base (f R x) : hub f R (x*2) = f x := by simp [hub]

theorem lookup (f R p x) : hub f R (address p x) = R p x := by
  have w : ∃ u : Cmd × Nat, address u.1 u.2 = address p x := ⟨(p,x),rfl⟩
  have k : ¬address p x % 2 = 0 := by unfold address;omega
  rw [hub,ite_eq_right k,dite_eq_left w]
  obtain ⟨u,v⟩ := uniqueAddress (choose_spec w)
  rw [u,v]

def fetch := Cmd.seq (raise .inc) .ask

theorem fetches (f R x) : Solves (hub f R) fetch x (f x) := by
  have e : Solves (hub f R) fetch x (hub f R (x*2)) :=
    .seq (timesTwo _ x) .ask
  rwa [base] at e

end Exchange

end
end TreeColors
