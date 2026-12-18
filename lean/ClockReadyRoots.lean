import ClockTypes

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

set_option pp.maxSteps 500
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem readysmallTypes : Prepared0 Dovetail.Code.seed.low 16 := by
  have v0 := l0_15.use bare
  have v1 := l0_16.use bare
  have v2 := l0_0.use bare
  have v3 := l0_17.use bare
  have v4 := l0_18.use bare
  have v5 := l0_19.use bare
  exact typeCons0 (Live.up (mark.{16,2,_} 0 v0) (n:=16) (by decide)) <|
    typeCons0 (Live.up (mark.{16,2,_} 0 v1) (n:=16) (by decide)) <|
    typeCons0 (Live.up (mark.{16,2,_} 0 v2) (n:=16) (by decide)) <|
    typeCons0 (Live.up (mark.{16,2,_} 0 v3) (n:=16) (by decide)) <|
    typeCons0 (Live.up (mark.{16,2,_} 0 v4) (n:=16) (by decide)) <|
    typeCons0 (Live.up (mark.{16,2,_} 0 v5) (n:=16) (by decide)) <|
    nil0

theorem readybigTypes : Prepared9 Dovetail.Code.seed.high 16 := by
  have v6 := l0_9.use bare
  have v7 := l0_9.use (ReturnLaw.Clock.opened.{16,10,_} v6)
  have v8 := piRule.{16,10,10,_} pi10_10 v6 v7
  have v9 := l0_10.use (ReturnLaw.Clock.opened.{16,10,_} v8)
  have v10 := l0_10.use bare
  have v11 := localInput.{16,11,_} v10
  have v12 := l0_9.use (ReturnLaw.Clock.opened.{16,10,_} v11)
  have v13 := piRule.{16,10,10,_} pi10_10 v11 v12
  have v14 := l0_10.use (ReturnLaw.Clock.opened.{16,10,_} v13)
  have v15 := piRule.{16,10,11,_} pi10_11 v13 v14
  have v16 := l9_8_10.use bare
  have v17 := appRule.{16,11,11,_} app11_11 v10 v15 v16 v6
  have v18 := localInput.{16,10,_} v6
  have v19 := bindRule.{16,10,10,_} lam10_10 v6 v7 v18
  have v20 := appRule.{16,10,11,_} app10_11 v8 v9 v17 v19
  have v21 := l0_49.use bare
  exact typeCons9 (Live.up (mark.{16,11,_} 0 v6) (n:=16) (by decide)) <|
    typeCons9 (Live.up (mark.{16,11,_} 4 v20) (n:=16) (by decide)) <|
    typeCons9 (Live.up (mark.{16,11,_} 0 v21) (n:=16) (by decide)) <|
    nil9

end
end ReturnLaw.Transfer
