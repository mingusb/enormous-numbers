import GalleryAlgebra

/-! A surface is a square of twenty-five tiles with two colour profiles.
A tile is a nonassociative overlay of pixels. Each profile carries four
typed filters. The source colour, target colour and the material used
for the background can have different types. -/

namespace Galleries
open Classical
noncomputable section

abbrev Tint.{u} := (A : Type u) × A

inductive Tile where
  | pixel (data : Tint.{4}) (tone : Nat)
  | lay (front back : Tile)

structure Filter.{u} where
  source : Type u
  target : Type u
  ground : Type u
  apply : source → target
  tone : source
  trail : List source

abbrev Duo.{u} (A : Type u) := Bool → A

structure Palette where
  images : Duo Tile
  light : Duo Nat
  matte : Duo Filter.{0}
  silk : Duo Filter.{1}
  satin : Duo Filter.{2}
  gloss : Duo Filter.{3}

abbrev Space := Fin 25
abbrev Image := (Space → Tile) × Palette

def sample.{u} {A : Type u} (x : A) : Tint.{u} := ⟨_,x⟩

-- One spectral band for each of the five material levels.
def black (z : Tint.{0}) : Tile := .pixel (sample (ULift.up.{4} z)) 0
def red (z : Tint.{1}) : Tile := .pixel (sample (ULift.up.{4} z)) 1
def green (z : Tint.{2}) : Tile := .pixel (sample (ULift.up.{4} z)) 2
def blue (z : Tint.{3}) : Tile := .pixel (sample (ULift.up.{4} z)) 3
def white (z : Tint.{4}) : Tile := .pixel z 4
def grey (n : Nat) := black (sample n)

def neutral.{u} : Filter.{u} := ⟨ULift.{u} Nat,ULift.{u} Nat,ULift.{u} Nat,id,ULift.up 0,[]⟩
def clear : Palette := ⟨fun _ => grey 0,fun _ => 0,fun _ => neutral,
  fun _ => neutral,fun _ => neutral,fun _ => neutral⟩

def solid (n : Nat) : Image := (fun _ => grey n, clear)

end
end Galleries
