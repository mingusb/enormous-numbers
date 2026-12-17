import RooksShapes

namespace Rooks
open Classical
noncomputable section


open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

theorem basic_mapOf : works Harmonics.mapOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact label.map inLarge (A:=fun i => (x i).1) (B:=fun i => (x i).2)
      (item.left r (baseSpace2 e) (baseSpace2 e)) (item.right r (baseSpace2 e) (baseSpace2 e))
  decide

theorem basic_behavior : works Harmonics.behavior 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact query.toFlag (readMap
      (item.left r (basePoint2 e) (label.prod inUpper (basePoint2 e) (basePoint2 e)))
      (item.left (item.right r (basePoint2 e) (label.prod inUpper (basePoint2 e)
        (basePoint2 e))) (basePoint2 e) (basePoint2 e))
      (item.right (item.right r (basePoint2 e) (label.prod inUpper (basePoint2 e)
        (basePoint2 e))) (basePoint2 e) (basePoint2 e)))
  decide

theorem basic_send : works Harmonics.send 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact query.toFlag (readList
      (item.left r (basePoint2 e) (label.prod inUpper (basePoint2 e) (basePoint2 e)))
      (item.left (item.right r (basePoint2 e) (label.prod inUpper (basePoint2 e)
        (basePoint2 e))) (basePoint2 e) (basePoint2 e))
      (item.right (item.right r (basePoint2 e) (label.prod inUpper (basePoint2 e)
        (basePoint2 e))) (basePoint2 e) (basePoint2 e)))
  decide

theorem basic_idle : works Harmonics.idle 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedTwo ([] : List (x i)))
      (label.empty inLarge (A:=fun i => x i) r)
  decide

end
end Rooks
