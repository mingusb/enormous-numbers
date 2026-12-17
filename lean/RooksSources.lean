import RooksShapes

namespace Rooks
open Classical
noncomputable section


open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

theorem basic_onBit : works Harmonics.onBit 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact highBit e
  decide

theorem basic_offBit : works Harmonics.offBit 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact highFalse e
  decide

theorem basic_onFlag : works Harmonics.onFlag 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact highFlag e
  decide

theorem basic_nor : works Harmonics.nor 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact query.toFlag ((truth (item.left r (highProp e) (highProp e))).either
      (truth (item.right r (highProp e) (highProp e)))).flip
  decide

theorem basic_start : works Harmonics.start 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact highZero e
  decide

theorem basic_tick : works Harmonics.tick 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact item.up inSmall up03 (advanceOne (item.down inSmall inUpper up03
      (r:=fun i => (x i).down) r (baseNat e)))
  decide

theorem basic_smallOf : works Harmonics.smallOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact item.up inMiddle up13 (item.see inSmall (A:=fun i => (x i).down.1)
      (r:=fun i => (x i).down.2) (unpack (more0 (by simp [next])) inMiddle
      (item.down inMiddle inUpper up13 (r:=fun i => (x i).down) r (basePoint0 e))))
  decide

theorem basic_memberOf : works Harmonics.memberOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact item.up inLarge up23 (item.see inMiddle (A:=fun i => (x i).down.1)
      (r:=fun i => (x i).down.2) (unpack (more1 (by simp [next])) inLarge
      (item.down inLarge inUpper up23 (r:=fun i => (x i).down) r (basePoint1 e))))
  decide

theorem basic_spaceOf : works Harmonics.spaceOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topSpace r
  decide

end
end Rooks
