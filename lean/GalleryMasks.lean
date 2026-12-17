import GalleryPigments

/-! A mask compares two images. Across the pair one can match two
tiles, match a tile against a superposition, compare palettes or
compare a tile with a calibrated swatch. -/

namespace Galleries
open Classical
noncomputable section

def swatches : List Swatch :=
  primary ++
  options Palette.matte (dyes black red) ++
  options Palette.silk (dyes red green) ++
  options Palette.satin (dyes green blue) ++
  options Palette.gloss (dyes blue white) ++
  options Palette.matte (glazing.{0,0} black red) ++
  options Palette.matte (glazing.{0,1} red green) ++
  options Palette.silk (glazing.{1,1} red green) ++
  options Palette.matte (glazing.{0,2} green blue) ++
  options Palette.silk (glazing.{1,2} green blue) ++
  options Palette.satin (glazing.{2,2} green blue) ++
  options Palette.matte (glazing.{0,3} blue white) ++
  options Palette.silk (glazing.{1,3} blue white) ++
  options Palette.satin (glazing.{2,3} blue white) ++
  options Palette.gloss (glazing.{3,3} blue white)

def pixel (i j : Space) : Plot Image := fun x y => x.1 i = y.1 j
def merge (i j k : Space) : Plot Image := fun x y => x.1 i = Tile.lay (y.1 j) (y.1 k)
def matchAt (i : Space) (f : Swatch) : Plot Image := fun x y => x.1 i = f y.2
def same : Plot Image := fun x y => x.2 = y.2
def cells := List.finRange 25

def calibrate : Plot Image := fun x y => y = solid (x.2.light false)

def backgrounds := calibrate :: same :: cells.flatMap fun i =>
  (cells.map (pixel i)) ++
  (cells.flatMap fun j => cells.map (merge i j)) ++
  swatches.map (matchAt i)

def arrangements : Nat → Nat
  | 0 => 1
  | n+1 => arrangements n * (n+1)

/-- One layer per ordering of all monochrome five-by-five rasters. -/
def depth := arrangements (2^25)

def score := record backgrounds solid depth

end
end Galleries
