import FusionLadders

/-! Store a dependent socket as five fields with two consistency tests.
The tests retain the type of the link and the type of the stored list.
The inverse is total on the subtype of valid packets. -/

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
universe u

abbrev Contents.{v} := Sample.{v} × Type v × Sample.{v} × Sample.{v} × Type v
def valid (v : Contents.{u}) :=
  v.2.2.1.1 = (v.1.1 → v.2.1) ∧ v.2.2.2.1.1 = List v.1.1

def dataOf (s : Socket.{u}) : Contents.{u} :=
  (s.current,s.link.1,vial s.link.2,vial s.memory,s.free)

def tagged (s : Socket.{u}) : Subtype valid.{u} := ⟨dataOf s,rfl,rfl⟩

def unpack (x : Subtype valid.{u}) : Socket.{u} :=
  ⟨x.val.1,⟨x.val.2.1,cast x.property.1 x.val.2.2.1.2⟩,
    cast x.property.2 x.val.2.2.2.1.2,x.val.2.2.2.2⟩

theorem data_roundtrip (x : Subtype valid.{u}) : tagged (unpack x) = x := by
  rcases x with ⟨⟨a,b,⟨f,g⟩,⟨l,m⟩,v⟩,p,q⟩
  change f = (a.1 → b) at p
  change l = List a.1 at q
  subst f
  subst l
  rfl

instance socketStorage [Vessel (Type u)] [Vessel Sample.{u}] : Vessel Socket.{u} :=
  vesselOf tagged unpack (fun _ => rfl) data_roundtrip

theorem extracted (x : Socket.{u}) :
    applyAt (dataOf x).1 (dataOf x).2.2.1 (dataOf x).2.1 =
      box (x.link.2 x.current.2) := by
  unfold applyAt
  rw [dite_eq_left (by rfl)]
  rfl

theorem prefixed (x : Socket.{u}) :
    pushInto (dataOf x).1 (dataOf x).2.2.2.1 =
      box (x.current.2 :: x.memory) := by
  unfold pushInto
  rw [dite_eq_left (by rfl)]
  rfl

def identityTest (V : Type u) (f : Sample.{u}) :=
  f.1 = (V → V) ∧ ∀ x : Sample.{u}, x.1 = V → applyAt x f V = x

theorem identityOnly (V : Type u) (f : Sample.{u}) :
    identityTest V f ↔ f = vial (@id V) := by
  constructor
  · rcases f with ⟨W,g⟩
    rintro ⟨e,h⟩
    change W = (V → V) at e
    subst W
    suffices d : g = id by rw [d];rfl
    funext x
    have a := h (vial x) rfl
    rw [applyAt,dite_eq_left (by rfl)] at a
    change (Sigma.mk V (g x) : Sample.{u}) = ⟨V,x⟩ at a
    exact eq_of_heq (Sigma.mk.inj a).2
  rintro rfl
  refine ⟨rfl,?_⟩
  rintro ⟨W,x⟩ e
  change W = V at e
  subst W
  rw [applyAt,dite_eq_left (by rfl)]
  rfl

theorem marks : Domain Mark 2 := Domain.num.prod samples4
theorem messages : Domain Message 5 := msgType marks

abbrev Connectors := Message × Nat × Socket.{0} × Socket.{1} × Socket.{2} × Socket.{3}
def pins (u : UnitPort) : Connectors :=
  (u.message,u.counter,u.low,u.middle,u.high,u.top)
instance : Vessel UnitPort :=
  vesselOf pins (fun (m,n,l,d,h,t) => ⟨m,n,l,d,h,t⟩) (fun _ => rfl) (fun _ => rfl)

abbrev Endpoints := (Nat → Message) × (Nat → UnitPort)
def ends (x : Site) : Endpoints := (x.channel,x.circuit)
instance : Vessel Site :=
  vesselOf ends (fun (c,f) => ⟨c,f⟩) (fun _ => rfl) (fun _ => rfl)

end
end Fusion.Bridge
