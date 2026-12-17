import BinderyBuild
import StrataVictory

namespace Bindery
open Classical
noncomputable section

open Locks

/-- Quantify over numeric spins only in a single site. -/
def assign (s : Setting) (i : Site) (n : Nat) := drift i s (file n)

theorem num {x} : weak x x ↔ ∃ j, x = natural j := by
  constructor
  · rintro ⟨i,_,p,_,_⟩
    exact ⟨_,p⟩
  rintro ⟨j,rfl⟩
  exact ⟨j,j,rfl,rfl,Nat.le_refl _⟩

theorem drawn.some {P : Setting → Prop} {n} (h : drawn P n) (i : Site) :
    drawn (fun s => ∃ j, P (assign s i j)) (n+2) := by
  apply ((((offsets i i).raise (Nat.zero_le n)).and h).choose i).congr
  intro s
  simp only [driftSame,num]
  constructor
  · rintro ⟨x,⟨j,u⟩,a⟩
    have z := congrArg plant u
    rw [right] at z
    subst x
    exact ⟨_,a⟩
  rintro ⟨j,u⟩
  exact ⟨plant (natural j),⟨j,back _⟩,u⟩

def opens (g : Gate) (n : Nat) :=
  ∀ i j, drawn (fun s =>
    ∃ a b, s i = file a ∧ s j = file b ∧ g a b) n

theorem atNumber (x : Spin) (i : Nat) : unplant x = natural i ↔ x = file i := by
  constructor
  · intro h
    exact (right x).symm.trans (congrArg _ h)
  rintro rfl
  exact back (natural i)

theorem usable {g : Gate} (u : g ∈ authorizations) : opens g (2*budget+2) := by
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp u
  intro i j
  have a := (offsets i i).raise (Nat.zero_le (2*budget))
  have b := (offsets j j).raise (Nat.zero_le (2*budget))
  apply (((simulate (n:=budget) h i j).and a).and (b.raise (Nat.le_succ _))).congr
  intro s
  simp only [num]
  constructor
  · rintro ⟨⟨c,⟨v,x⟩⟩,w,y⟩
    rw [x,y] at c
    exact ⟨v,w,(atNumber _ _).mp x,(atNumber _ _).mp y,c⟩
  rintro ⟨v,w,x,y,c⟩
  have e := (atNumber _ _).mpr x
  have t := (atNumber _ _).mpr y
  exact ⟨⟨by rw [e,t];exact c,_,e⟩,_,t⟩

theorem opens.turn {g n} (u : opens g n) : opens (fun i j => g j i) n := by
  intro i j
  apply (u j i).congr
  intro s
  constructor <;> rintro ⟨a,b,x,y,c⟩ <;> exact ⟨b,a,y,x,c⟩

theorem lookup {p} (h : Spectrum.binary p) : opens p (2*budget+2) := by
  apply usable
  apply extract (n:=expense) _ within
  have a := ((computes.self input).left)
  have b := ((computes.self input).right)
  exact (readBinary h a b).raise (m:=expense) (by unfold expense;omega)

end
end Bindery
