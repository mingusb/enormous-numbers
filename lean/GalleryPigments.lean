import GallerySurface

/-! Access a palette through finite tables of operations. A stencil
can use either of its two colour profiles in either argument. -/

namespace Galleries
open Classical
noncomputable section

abbrev Swatch := Palette → Tile
abbrev Tool.{u} (A : Type u) := A → A → Tile

def options.{u} {A : Type u} (f : Palette → Duo A) (tools : List (Tool A)) : List Swatch :=
  tools.flatMap fun g => [false,true].flatMap fun i =>
    [false,true].map fun j p => g (f p i) (f p j)

def standards : List Tile :=
  [black (sample false),black (sample true),black (sample ()),
   black (sample False),black (sample True),red (sample Nat),red (sample Int),
   red (sample Bool),red (sample Unit),red (sample Prop),green (sample Type),
   blue (sample (Type 1)),white (sample (Type 2)),green (sample Tint.{0}),
   blue (sample Tint.{1}),white (sample Tint.{2})]

def blend : List (Nat → Nat → Nat) :=
  [(· + ·),(· - ·),(· * ·),(· / ·),(· % ·),(· ^ ·),min,max,
   fun x _ => x,fun _ _ => 0,fun _ _ => 1,
   fun x _ => x+1, fun x y => x+y+1,fun x y => x*y+1]

def primary : List Swatch :=
  standards.map (fun a _ => a) ++
  options Palette.images [fun a _ => a,Tile.lay] ++
  options Palette.light (blend.map (fun f a b => grey (f a b)))

abbrev Mix.{u,v} (A : Type u) (B : Type v) := A → A → B

def tones.{u} : List (Mix Filter.{u} Tint.{u}) :=
  [fun x _ => sample x.tone,
   fun x _ => sample x.apply,
   fun x _ => sample (x.apply x.tone),
   fun x _ => sample x.trail,
   fun x _ => sample (x.tone::x.trail),
   fun x _ => sample ([] : List x.ground),
   fun x _ => sample (fun _ : x.source => x.tone),
   fun x _ => sample (x.tone,x.trail),
   fun x _ => sample (x.tone,x.apply x.tone),
   fun x y => sample (x.tone,y.tone),
   fun x y => sample (x.apply x.tone,y.tone),
   fun x y => sample (x.apply x.tone,y.apply y.tone)]

def media.{u} : List (Mix Filter.{u} (Type u)) :=
  [fun x _ => x.source,fun x _ => x.target,fun x _ => x.ground,
   fun x _ => List x.source,fun x _ => List x.ground,
   fun x _ => x.source × x.ground,fun x _ => x.ground → x.source,
   fun x y => x.ground × y.ground,fun x y => x.ground → y.ground,
   fun x y => x.source → y.target]

def dyes.{u} (a : Tint.{u} → Tile) (b : Tint.{u+1} → Tile) : List (Tool Filter.{u}) :=
  (tones.map fun f x y => a (f x y)) ++
  (tones.map fun f x y => b (sample (f x y))) ++
  (media.map fun f x y => b (sample (f x y)))

def glazing.{u,v} (a : Tint.{max u v} → Tile) (b : Tint.{max u v+1} → Tile) : List (Tool Filter.{u}) :=
  (tones.map fun f x y => a (sample (ULift.up.{v} (f x y).2))) ++
  (media.map fun f x y => b (sample (ULift.{v} (f x y))))

end
end Galleries
