import CaucusSize
import SubstitutionVictory

/-! Comparison only. Flatten the complete path code into a word,
and identify the word uniquely by reading the two branches. -/
namespace Caucus
open Classical
noncomputable section

open Tickets (Address Pattern)
open Locks (Object)

def path : Object → Dossier
  | .literal k x => code (k,x)
  | .pair u v => bond (path u) (path v)

theorem onto (z : Dossier) : ∃ x, path x = z := by
  obtain ⟨p,h⟩ := z
  induction h with
  | one a => exact ⟨.literal a.1 a.2,rfl⟩
  | two _ _ l r =>
    obtain ⟨u,a⟩ := l
    obtain ⟨v,b⟩ := r
    exact ⟨.pair u v,by rw [path,a,b]; rfl⟩

theorem oneToOne {x y} (e : path x = path y) : x = y := by
  have value (u) : (path x).val u = (path y).val u := congrArg (fun p : Dossier => p.val u) e
  clear e
  induction x generalizing y with
  | literal i v =>
    have t := value []
    cases y <;> simp [path,bond,code,divide,atRoot] at t
    simp [t]
  | pair a b ha hb =>
    cases y with
    | literal => have := value [];simp [path,bond,code,divide,atRoot] at this
    | pair c d =>
      have u : a = c := ha fun s => value (false::s)
      have v : b = d := hb fun s => value (true::s)
      rw [u,v]

def convert (s : Address) := path (Tickets.parse s)
def unfoldPath (p : Dossier) := Tickets.printTree (choose (onto p))

@[simp] theorem inverse (p : Dossier) : convert (unfoldPath p) = p := by
  rw [convert,unfoldPath,Tickets.original,choose_spec (onto p)]

@[simp] theorem restore (s : Address) : unfoldPath (convert s) = s := by
  unfold unfoldPath
  have e := @oneToOne _ (Tickets.parse s) (choose_spec (onto (convert s)))
  rw [e,Tickets.code]

@[simp] theorem joined (s t : Address) :
    convert (Tickets.paste s t) = bond (convert s) (convert t) := by
  have e : Tickets.paste s t =
      Tickets.printTree (.pair (Tickets.parse s) (Tickets.parse t)) := by
    rw [Tickets.printTree,Tickets.code,Tickets.code]
  rw [e,convert,Tickets.original]
  rfl

@[simp] theorem leaf (i x) : convert (Tickets.ink i x) = code (i,x) := by
  change path (Tickets.parse (Tickets.printTree (.literal i x))) = _
  rw [Tickets.original]
  rfl

@[simp] theorem encodeNumber (i) : convert (Tickets.numeral i) = mark i := leaf _ _
@[simp] theorem readNumber (i) : unfoldPath (mark i) = Tickets.numeral i := by
  rw [← encodeNumber,restore]

end
end Caucus
