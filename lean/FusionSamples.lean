import FusionVessels

/-! A packaged sample consists of a space and a point. The levels
are Lean universes. We use all levels strictly below the vessel
universe and every permitted upward change of level. -/

namespace Fusion
open Classical
noncomputable section

abbrev Sample.{u} := (A : Type u) × A
def vial.{u} {A : Type u} (a : A) : Sample.{u} := ⟨A,a⟩

def combine.{u} (a b : Sample.{u}) := vial (a.2,b.2)
def constant.{u} (a : Sample.{u}) := vial (fun _ : a.1 => a.2)
def seriesOf.{u} (X : Type u) := vial ([] : List X)
def pushInto.{u} (a l : Sample.{u}) :=
  if h : l.1 = List a.1 then vial (a.2 :: cast h l.2) else a

def applyAt.{u} (a f : Sample.{u}) (B : Type u) :=
  if h : f.1 = (a.1 → B) then vial (cast h f.2 a.2) else a

def takeUp.{u,v} (a : Sample.{u}) := vial (ULift.up.{v} a.2)
def spaceUp.{u,v} (X : Type u) := ULift.{v} X
def caseUp.{u} (a : Sample.{u}) := vial a
def labelUp.{u} (A : Type u) := vial A

instance : Vessel (Type 0) where
  carrier := ULift.{8} (Type 0)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{0}) where
  carrier := ULift.{8} (Sample.{0})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 1) where
  carrier := ULift.{8} (Type 1)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{1}) where
  carrier := ULift.{8} (Sample.{1})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 2) where
  carrier := ULift.{8} (Type 2)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{2}) where
  carrier := ULift.{8} (Sample.{2})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 3) where
  carrier := ULift.{8} (Type 3)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{3}) where
  carrier := ULift.{8} (Sample.{3})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 4) where
  carrier := ULift.{8} (Type 4)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{4}) where
  carrier := ULift.{8} (Sample.{4})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 5) where
  carrier := ULift.{8} (Type 5)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{5}) where
  carrier := ULift.{8} (Sample.{5})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 6) where
  carrier := ULift.{8} (Type 6)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{6}) where
  carrier := ULift.{8} (Sample.{6})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 7) where
  carrier := ULift.{8} (Type 7)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{7}) where
  carrier := ULift.{8} (Sample.{7})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

def layer.{u} [Vessel (Type u)] [Vessel Sample.{u}] : List Reaction :=
  [stock (Type u), stock Sample.{u},
   prepared (fun t : Sample.{u} => t.1),
   prepared (@Prod.{u,u}), prepared (fun A B : Type u => (A → B)),
   prepared (@List.{u}), prepared (@combine.{u}), prepared (@constant.{u}),
   prepared (@seriesOf.{u}), prepared (@pushInto.{u}), prepared (@applyAt.{u})]

def climb.{u} [Vessel (Type u)] [Vessel Sample.{u}]
    [Vessel (Type (u+1))] [Vessel Sample.{u+1}] : List Reaction :=
  [prepared (@caseUp.{u}), prepared (@labelUp.{u}),
   prepared (Type u),prepared Sample.{u}]

def exchange.{u,v} [Vessel (Type u)] [Vessel Sample.{u}]
    [Vessel (Type (max u v))] [Vessel Sample.{max u v}] : List Reaction :=
  [prepared (@takeUp.{u,v}), prepared (@spaceUp.{u,v})]

def strata : List (List Reaction) :=
  [layer.{0},
    climb.{0},
    exchange.{0,0},
    exchange.{0,1},
    exchange.{0,2},
    exchange.{0,3},
    exchange.{0,4},
    exchange.{0,5},
    exchange.{0,6},
    exchange.{0,7},
    layer.{1},
    climb.{1},
    exchange.{1,1},
    exchange.{1,2},
    exchange.{1,3},
    exchange.{1,4},
    exchange.{1,5},
    exchange.{1,6},
    exchange.{1,7},
    layer.{2},
    climb.{2},
    exchange.{2,2},
    exchange.{2,3},
    exchange.{2,4},
    exchange.{2,5},
    exchange.{2,6},
    exchange.{2,7},
    layer.{3},
    climb.{3},
    exchange.{3,3},
    exchange.{3,4},
    exchange.{3,5},
    exchange.{3,6},
    exchange.{3,7},
    layer.{4},
    climb.{4},
    exchange.{4,4},
    exchange.{4,5},
    exchange.{4,6},
    exchange.{4,7},
    layer.{5},
    climb.{5},
    exchange.{5,5},
    exchange.{5,6},
    exchange.{5,7},
    layer.{6},
    climb.{6},
    exchange.{6,6},
    exchange.{6,7},
    layer.{7},
    exchange.{7,7}]

end
end Fusion
