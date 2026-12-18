import DovetailConstructors

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! Reindex data, maps and products at each available storage level.
These are instructions for handling types as data, including packages
whose contents have different types at different times. -/

open Fusion.Dot

structure Media.{i} where
  dest : Type i → Index
  send : {A : Type i} → A → dest A
  read : {A : Type i} → dest A → A

def port0 : Media.{0} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port1 : Media.{1} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port2 : Media.{2} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port3 : Media.{3} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port4 : Media.{4} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port5 : Media.{5} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port6 : Media.{6} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port7 : Media.{7} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port8 : Media.{8} := ⟨ULift.{8},ULift.up,ULift.down⟩

def send1 (a : Media.{u}) (b : Media.{v}) {A : Type u} {B : Type v} (f : A → B) :=
  point (fun x : a.dest A => b.send (f (a.read x)))

def send2 (a : Media.{u}) {A B C : Type u} (f : A → B → C) :=
  point (fun (x : a.dest A) (y : a.dest B) => a.send (f (a.read x) (a.read y)))

def send3 (a : Media.{u}) {A B C D : Type u} (f : A → B → C → D) :=
  point (fun (x : a.dest A) (y : a.dest B) (z : a.dest C) =>
    a.send (f (a.read x) (a.read y) (a.read z)))

def bundle {A : Type u} (a : A) : Tagged.{u} := ⟨A,a⟩

def attempt (X : Type u) (f d : Tagged.{u}) (k : X → Tagged.{u}) : Tagged.{u} :=
  if h : f.1 = X then k (cast h f.2) else d

def localMaps (m : Media.{u+1}) : List Message :=
  [space (m.dest (Type u)), space (m.dest Tagged.{u}),
   send1 m m (fun a : Tagged.{u} => a.1),
   send1 m m (@List.{u}), send1 m m (@Option.{u}),
   send2 m (@Prod.{u,u}),send2 m (@Sum.{u,u}),send2 m (fun A B : Type u => A → B),
   send2 m (fun x y : Tagged.{u} => bundle (x.2,y.2)),
   send2 m (fun x y : Tagged.{u} => bundle (fun _ : x.1 => y.2)),
   send1 m m (fun A : Type u => bundle ([] : List A)),
   send2 m (fun x l : Tagged.{u} => attempt (List x.1) l x fun v => bundle (x.2 :: v)),
   send3 m (fun (a f : Tagged.{u}) (B : Type u) =>
     attempt (a.1 → B) f a fun g => bundle (g a.2)),
   send1 m m (fun x : Tagged.{u} => bundle (some x.2)),
   send1 m m (fun A : Type u => bundle (none : Option A))]

def nextMaps (m : Media.{u+1}) (n : Media.{u+2}) : List Message :=
  [send1 m n (@bundle Tagged.{u}), send1 m n (@bundle (Type u)),
   point (n.send (Type u)),point (n.send Tagged.{u})]

def upMaps (m : Media.{u+1}) (n : Media.{(max u v)+1}) : List Message :=
  [send1 m n (fun x : Tagged.{u} => bundle (ULift.up.{v} x.2)),
   send1 m n (@ULift.{v,u})]

def bands : List (List Message) :=
  [localMaps.{0} port1,
   nextMaps.{0} port1 port2,
   upMaps.{0,0} port1 port1,
   localMaps.{1} port2,
   nextMaps.{1} port2 port3,
   upMaps.{0,1} port1 port2,
   upMaps.{1,1} port2 port2,
   localMaps.{2} port3,
   nextMaps.{2} port3 port4,
   upMaps.{0,2} port1 port3,
   upMaps.{1,2} port2 port3,
   upMaps.{2,2} port3 port3,
   localMaps.{3} port4,
   nextMaps.{3} port4 port5,
   upMaps.{0,3} port1 port4,
   upMaps.{1,3} port2 port4,
   upMaps.{2,3} port3 port4,
   upMaps.{3,3} port4 port4,
   localMaps.{4} port5,
   nextMaps.{4} port5 port6,
   upMaps.{0,4} port1 port5,
   upMaps.{1,4} port2 port5,
   upMaps.{2,4} port3 port5,
   upMaps.{3,4} port4 port5,
   upMaps.{4,4} port5 port5,
   localMaps.{5} port6,
   nextMaps.{5} port6 port7,
   upMaps.{0,5} port1 port6,
   upMaps.{1,5} port2 port6,
   upMaps.{2,5} port3 port6,
   upMaps.{3,5} port4 port6,
   upMaps.{4,5} port5 port6,
   upMaps.{5,5} port6 port6,
   localMaps.{6} port7,
   nextMaps.{6} port7 port8,
   upMaps.{0,6} port1 port7,
   upMaps.{1,6} port2 port7,
   upMaps.{2,6} port3 port7,
   upMaps.{3,6} port4 port7,
   upMaps.{4,6} port5 port7,
   upMaps.{5,6} port6 port7,
   upMaps.{6,6} port7 port7,
   localMaps.{7} port8,
   upMaps.{0,7} port1 port8,
   upMaps.{1,7} port2 port8,
   upMaps.{2,7} port3 port8,
   upMaps.{3,7} port4 port8,
   upMaps.{4,7} port5 port8,
   upMaps.{5,7} port6 port8,
   upMaps.{6,7} port7 port8,
   upMaps.{7,7} port8 port8]

def broadcasts (l : List Message) := l.map fun m => post.{9} m

end
end Dovetail.Code
