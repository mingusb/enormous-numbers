import CanopyCorrespondence

/-! Discharge the coordinate identities on whole lists. The
finite index maps are checked against all the real observations. -/

namespace Canopy.Bridge
open Classical Galleries
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def pointIds : List Nat := [0,2,1,3,4,5,6,10,8,56,63,64]
def spaceIds : List Nat := [0,1,2,3,5,8,30,23,41,34]
def plainIds := pointIds ++ pointIds.map (147+·) ++ spaceIds.map (105+·)
def movedIds := pointIds.map (42+·) ++ spaceIds

theorem raw.{u} (r : Palette → Duo Galleries.Filter.{u}) (s : UnitPort → Socket.{u})
    (h : ∀ x i, r (palette x) i = filterOf (s (pickPort x i)))
    (a : Datum.{u} → Message) (b : Datum.{u+1} → Message) :
    sampled (options r (dyes (receive ∘ a) (receive ∘ b))) (fromSocket s (direct a b)) := by
  apply listed plainIds
  · change ∀ k ∈ plainIds, k < 252
    decide
  intro i j
  simp only [h]
  rfl

theorem via.{u,v} (r : Palette → Duo Galleries.Filter.{u}) (s : UnitPort → Socket.{u})
    (h : ∀ x i, r (palette x) i = filterOf (s (pickPort x i)))
    (a : Datum.{max u v} → Message) (b : Datum.{max u v+1} → Message) :
    sampled (options r (glazing.{u,v} (receive ∘ a) (receive ∘ b)))
      (fromSocket s (lifted.{u,v} a b)) := by
  apply listed movedIds
  · change ∀ k ∈ movedIds, k < 147
    decide
  intro i j
  simp only [h]
  rfl

end
end Canopy.Bridge
