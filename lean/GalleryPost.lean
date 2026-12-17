import GalleryCanvas
import ApogeeVictory

/-! Comparison only. Put the letter on the tile one attachment at a
time. Keep all typed values unchanged, including the history. -/

namespace Galleries
open Classical
noncomputable section

open Exchanges (Letter attach plain Parcel Drawer Tray Office)
attribute [local irreducible] swatches backgrounds depth Exchanges.rounds Exchanges.lenses

def draw : Letter → Tile :=
  Letter.rec (motive_1:=fun _ => Tile) (motive_2:=fun _ => Tile → Tile)
    (fun n a _ f => f (.pixel a n)) id (fun _ _ x h t => .lay x (h t))

def mail : Tile → Letter
  | .pixel a n => plain n a
  | .lay x y => attach (mail x) (mail y)

@[simp] theorem added (x y) : draw (attach x y) = .lay (draw x) (draw y) := by
  cases y
  rfl

@[simp] theorem drawMail (x) : draw (mail x) = x := by
  induction x with
  | pixel => rfl
  | lay _ _ a b => rw [mail,added,a,b]

@[simp] theorem mailDraw (x) : mail (draw x) = x :=
  Letter.rec (motive_1:=fun s => mail (draw s) = s)
    (motive_2:=fun l => ∀ n a, mail (draw (.send n a l)) = .send n a l)
    (fun n a _ f => f n a)
    (fun _ _ => rfl)
    (fun x l p q n a => by
      change mail (draw (attach x (.send n a l))) = _
      rw [added,mail,p,q]
      rfl) x

theorem drawEq {x y} : draw x = draw y ↔ x = y :=
  ⟨fun e => by simpa only [mailDraw] using congrArg mail e,congrArg draw⟩

theorem mailEq {x y} : mail x = mail y ↔ x = y :=
  ⟨fun e => by simpa only [drawMail] using congrArg draw e,congrArg mail⟩

def back.{u} (p : Filter.{u}) : Parcel.{u} :=
  ⟨sample p.tone,p.trail,p.target,p.apply,p.ground⟩

def ink.{u} (p : Parcel.{u}) : Filter.{u} :=
  ⟨p.contents.1,p.output,p.spare,p.reader,p.contents.2,p.history⟩

def recover (s : Palette) : Tray := fun b =>
  ⟨mail (s.images b),s.light b,back (s.matte b),back (s.silk b),back (s.satin b),back (s.gloss b)⟩

def paint (s : Tray) : Palette :=
  ⟨fun b => draw (s b).id,fun b => (s b).credit,fun b => ink (s b).first,
   fun b => ink (s b).second,fun b => ink (s b).third,fun b => ink (s b).fourth⟩

@[simp] theorem repainted (s) : paint (recover s) = s := by
  simp only [paint,recover,drawMail];rfl

@[simp] theorem recovered (s) : recover (paint s) = s := by
  funext b
  simp only [paint,recover,mailDraw];rfl

end
end Galleries
