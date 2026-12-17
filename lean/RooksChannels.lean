import RooksShapes

namespace Rooks
open Classical
noncomputable section


open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

theorem basic_clockIn : works Harmonics.clockIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embed (x i).down)
      (item.up inSmall up02 (item.down inSmall inUpper up03 (r:=fun i => (x i).down) r (baseNat e)))
  decide

theorem basic_bitIn : works Harmonics.bitIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embed (x i).down)
      (item.up inSmall up02 (item.down inSmall inUpper up03 (r:=fun i => (x i).down) r (baseBool e)))
  decide

theorem basic_flagIn : works Harmonics.flagIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embed (x i).down)
      (item.up inSmall up02 (item.down inSmall inUpper up03 (r:=fun i => (x i).down) r (baseProp e)))
  decide

theorem basic_domainIn : works Harmonics.domainIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedOne (x i).down)
      (item.up inMiddle up12 (item.down inMiddle inUpper up13 (r:=fun i => (x i).down) r (baseSpace0 e)))
  decide

theorem basic_smallIn : works Harmonics.smallIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedOne (x i).down)
      (item.up inMiddle up12 (item.down inMiddle inUpper up13 (r:=fun i => (x i).down) r (basePoint0 e)))
  decide

theorem basic_familyIn : works Harmonics.familyIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedTwo (x i).down)
      (item.down inLarge inUpper up23 (r:=fun i => (x i).down) r (baseSpace1 e))
  decide

theorem basic_memberIn : works Harmonics.memberIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedTwo (x i).down)
      (item.down inLarge inUpper up23 (r:=fun i => (x i).down) r (basePoint1 e))
  decide

theorem basic_freeIn : works Harmonics.freeIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedTwo (x i).down)
      (item.down inLarge inUpper up23 (r:=fun i => (x i).down) r h)
  decide

theorem basic_busOf : works Harmonics.busOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact label.list inLarge (A:=fun i => x i) r
  decide

end
end Rooks
