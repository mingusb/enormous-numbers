import BinderyAccess

namespace Bindery
open Classical
noncomputable section

open Locks
attribute [local irreducible] budget

theorem fileOne {i j : Nat} (h : file i = file j) : i = j :=
  natFaithful (injective (x:=natural i) (y:=natural j) h)

def mention (q g : Gate) (i : Nat) := ∃ a b, q i a ∧ g a b

theorem press {g q} (e : Spectrum.binary q) (h : opens g (2*budget+2)) :
    mention q g ∈ catalogues := by
  have d := (((lookup e .a .b).and (h .b .c)).choose .c).choose .b
  obtain ⟨p,s,u⟩ := d.raise (Nat.le_trans (by omega) room)
  refine List.mem_map.mpr ⟨p,s,?_⟩
  funext i
  apply propext
  have t := u (fun _ => file i)
  simp only [driftOther (show Site.a ≠ .c by decide),driftOther (show Site.a ≠ .b by decide),
    driftOther (show Site.b ≠ .c by decide),driftSame] at t
  refine t.trans ?_
  constructor
  · rintro ⟨x,y,⟨j,k,r,h,a⟩,l,m,w,_,b⟩
    rw [← fileOne r,fileOne (h.symm.trans w)] at a
    exact ⟨_,_,a,b⟩
  rintro ⟨j,k,a,b⟩
  exact ⟨file j,file k,⟨i,j,rfl,rfl,a⟩,j,k,rfl,rfl,b⟩

def tranche (f : Nat → Nat) (j : Nat) := f (factorial (j+1))

theorem retained {g f} (e : Spectrum.binary (fun i j => i ≤ tranche f j))
    (h : opens g (2*budget+2)) {k} (w : localTo g k) {x y} (v : g x y) :
    ∀ i, i ≤ tranche f x → listed catalogues i := by
  obtain ⟨m,t⟩ := Distances.finiteRange (tranche f) k
  intro i d
  refine ⟨_,press e h,⟨m,?_⟩,x,y,d,v⟩
  rintro j ⟨a,b,u,z⟩
  exact Nat.lt_of_le_of_lt u (t _ (w _ _ z).1)

end
end Bindery
