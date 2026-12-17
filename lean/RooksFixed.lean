import RooksSources
import RooksChannels
import RooksPanels

namespace Rooks
open Classical
noncomputable section

theorem starting {b} (r : b ∈ Harmonics.fixed) : works b 256 := by
  simp [Harmonics.fixed] at r
  rcases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact basic_onBit
  · exact basic_offBit
  · exact basic_onFlag
  · exact basic_nor
  · exact basic_start
  · exact basic_tick
  · exact basic_smallOf
  · exact basic_memberOf
  · exact basic_spaceOf
  · exact basic_clockIn
  · exact basic_bitIn
  · exact basic_flagIn
  · exact basic_domainIn
  · exact basic_smallIn
  · exact basic_familyIn
  · exact basic_memberIn
  · exact basic_freeIn
  · exact basic_busOf
  · exact basic_mapOf
  · exact basic_behavior
  · exact basic_send
  · exact basic_idle

end
end Rooks
