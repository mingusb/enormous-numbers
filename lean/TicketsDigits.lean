import TicketsCoverage

namespace Tickets
open Classical
noncomputable section

open Bindery (Spin)
universe u v

theorem leaf (i x) : write (.root i x []) = ink i x := by
  change write (Bindery.plant (.literal i x)) = _
  rw [write,Bindery.back]
  rfl

def pad.{i} : Digits.{i} :=
  ⟨Bindery.point,Bindery.point,[],_,id,Bindery.point.1,Bindery.point.1⟩
def blank : Valuation := ⟨numeral 0,numeral 0,0,0,pad,pad,pad,pad⟩

def onto {A : Type u} (k : Valuation → A) := ∀ x, ∃ t, k t = x
theorem onto0 : onto Valuation.u := fun x => ⟨{blank with u:=x},rfl⟩
theorem onto1 : onto Valuation.v := fun x => ⟨{blank with v:=x},rfl⟩
theorem onto2 : onto Valuation.w := fun x => ⟨{blank with w:=x},rfl⟩
theorem onto3 : onto Valuation.z := fun x => ⟨{blank with z:=x},rfl⟩

variable {k : Valuation → Digits.{u}}

def splice (k : Valuation → Digits.{u}) (t : Valuation) : Bindery.Row.{u} :=
  ⟨(k t).x,(k t).output,(k t).op,(k t).tail⟩

theorem onto.row (a : onto k) : onto (splice k) := by
  rintro ⟨x,B,f,l⟩
  obtain ⟨t,w⟩ := a ⟨x,x,l,B,f,x.1,x.1⟩
  exact ⟨t,by rw [splice,w]⟩

theorem onto.types (a : onto k) : onto (fun t => ((k t).first,(k t).second)) := by
  rintro ⟨A,B⟩
  obtain ⟨t,w⟩ := a {pad with first:=A,second:=B}
  exact ⟨t,by dsimp only; rw [w]⟩

theorem onto.pair (a : onto k) : onto (fun t => ((k t).x,(k t).y)) := by
  rintro ⟨x,y⟩
  obtain ⟨t,w⟩ := a ⟨x,y,[],_,id,x.1,y.1⟩
  exact ⟨t,by dsimp only; rw [w]⟩

theorem onto.first (a : onto k) : onto (fun t => (k t).first) := by
  intro A
  obtain ⟨t,w⟩ := a {pad with first:=A}
  exact ⟨t,by dsimp only; rw [w]⟩

theorem onto.item (a : onto k) : onto (fun t => (k t).x) := by
  intro x
  obtain ⟨t,w⟩ := a ⟨x,x,[],_,id,x.1,x.1⟩
  exact ⟨t,by dsimp only; rw [w]⟩

def supplies (k : Valuation → Digits.{u}) (a : Payload.{u} → Spin)
    (t : Type u → Spin) (b : Payload.{u} → Spin) :=
  has (values k (write ∘ a) (write ∘ t) (write ∘ b))

end
end Tickets
