import BinderyField

namespace Bindery
open Classical
noncomputable section

universe u v

def spot0 (v : Sample.{0}) := Spin.root 0 (unitOf (ULift.up.{4} v)) []
def spot1 (v : Sample.{1}) := Spin.root 1 (unitOf (ULift.up.{4} v)) []
def spot2 (v : Sample.{2}) := Spin.root 2 (unitOf (ULift.up.{4} v)) []
def spot3 (v : Sample.{3}) := Spin.root 3 (unitOf (ULift.up.{4} v)) []

def top {A : Type 4} (v : A) := Spin.root 4 (unitOf v) []
def file (i : Nat) := spot0 (unitOf i)

/-- Measurements of labels and numeric displacements. -/
def scales :=
  sheet (A:=Spin) [id,fun _ => file 0,fun _ => spot0 (unitOf True),
    fun _ => spot0 (unitOf true),fun _ => spot0 (unitOf ()),
    fun _ => spot1 (unitOf Nat),fun _ => spot1 (unitOf Prop),
    fun _ => spot1 (unitOf Bool),fun _ => spot1 (unitOf Unit),
    fun _ => spot2 (unitOf Type),fun _ => spot2 (unitOf Sample.{0}),
    fun _ => spot3 (unitOf (Type 1)),fun _ => spot3 (unitOf Sample.{1}),
    fun _ => top (Type 2),fun _ => top Sample.{2}] ++
  sheet (A:=Spin × Spin) [Prod.fst,Prod.snd,fun z => join z.1 z.2] ++
  sheet (A:=Nat × Nat) [fun z => file z.1,fun z => file z.2,
    fun z => file (z.1+z.2),fun z => file (z.1+1),fun z => file (z.1*z.2)]

abbrev Row.{i} := (x : Sample.{i}) × (B : Type i) × (x.1 → B) × List x.1

def readings (a : Sample.{u} → Spin) (t : Type u → Spin) (b : Sample.{u} → Spin) :=
  sheet (A:=Row.{u}) [
    fun z => a z.1,
    fun z => b z.1,
    fun z => t z.1.1,
    fun z => a (unitOf (fun _ : z.1.1 => z.1.2)),
    fun z => join (a z.1) (a (unitOf z.2.2.2)),
    fun z => a (unitOf (z.1.2::z.2.2.2)),
    fun z => join (a (unitOf z.2.2.1)) (join (a z.1) (t z.2.1)),
    fun z => a (unitOf (z.2.2.1 z.1.2))] ++
  sheet (A:=Type u × Type u) [
    fun z => t z.1,
    fun z => t (List z.1),
    fun z => a (unitOf ([] : List z.1)),
    fun z => join (t z.1) (t z.2),
    fun z => t (z.1 × z.2),
    fun z => t (z.1 → z.2)] ++
  sheet (A:=Sample.{u} × Sample.{u}) [
    fun z => a z.1,fun z => a z.2,fun z => join (a z.1) (a z.2),
    fun z => a (unitOf (z.1.2,z.2.2))]

end
end Bindery
