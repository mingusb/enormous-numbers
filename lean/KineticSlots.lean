import KineticMachines

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


theorem Built.sim_Scan_Box_p : Built TreeColors.Scan.Box.p 3000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Scan_Box
    apply ((Routed.var _ TreeColors.Scan.Box).trace.r.l).eq
    rintro ⟨_,a⟩
    cases a
    change left (right (Paint_Scan_Box.encode (.mk _ _ _ _))) = _
    simp only [Paint_Scan_Box.encode,rightPair,leftPair]
  decide

theorem Built.sim_Scan_Box_e : Built TreeColors.Scan.Box.e 3000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Scan_Box
    apply ((Routed.var _ TreeColors.Scan.Box).trace.r.r.l).eq
    rintro ⟨_,a⟩
    cases a
    change left (right (right (Paint_Scan_Box.encode (.mk _ _ _ _)))) = _
    simp only [Paint_Scan_Box.encode,rightPair,leftPair]
  decide

theorem Built.sim_Scan_Box_q : Built TreeColors.Scan.Box.q 3000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Scan_Box
    apply ((Routed.var _ TreeColors.Scan.Box).trace.r.r.r.l).eq
    rintro ⟨_,a⟩
    cases a
    change left (right (right (right (Paint_Scan_Box.encode (.mk _ _ _ _))))) = _
    simp only [Paint_Scan_Box.encode,rightPair,leftPair]
  decide

theorem Built.sim_Scan_Box_d : Built TreeColors.Scan.Box.d 3000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Scan_Box
    apply ((Routed.var _ TreeColors.Scan.Box).trace.r.r.r.r.l).eq
    rintro ⟨_,a⟩
    cases a
    change left (right (right (right (right (Paint_Scan_Box.encode (.mk _ _ _ _)))))) = _
    simp only [Paint_Scan_Box.encode,rightPair,leftPair]
  decide

end
end Kinetic
