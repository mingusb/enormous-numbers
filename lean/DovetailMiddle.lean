import DovetailLower

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem hasLocal2 : Knows.{9} (Fusion.layer.{2}) 223 :=
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=7) rfl)) (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=7) rfl))) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  hasNilG

theorem hasNext2 : Knows.{9} (Fusion.climb.{2}) 65 :=
  prependDevice (castBand (l:=nextMaps.{2} port3 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=8) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{2} port3 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=8) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{2} port3 port4) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=8) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{2} port3 port4) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=8) rfl)) <|
  hasNilG

theorem hasMove22 : Knows.{9} (Fusion.exchange.{2,2}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,2} port3 port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=11) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,2} port3 port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=11) rfl)) <|
  hasNilG

theorem hasMove23 : Knows.{9} (Fusion.exchange.{2,3}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,3} port3 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=16) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,3} port3 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=16) rfl)) <|
  hasNilG

theorem hasMove24 : Knows.{9} (Fusion.exchange.{2,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,4} port3 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=22) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,4} port3 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=22) rfl)) <|
  hasNilG

theorem hasMove25 : Knows.{9} (Fusion.exchange.{2,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,5} port3 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=29) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,5} port3 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=29) rfl)) <|
  hasNilG

theorem hasMove26 : Knows.{9} (Fusion.exchange.{2,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,6} port3 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=37) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,6} port3 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=37) rfl)) <|
  hasNilG

theorem hasMove27 : Knows.{9} (Fusion.exchange.{2,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,7} port3 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=45) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,7} port3 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=45) rfl)) <|
  hasNilG

theorem hasLocal3 : Knows.{9} (Fusion.layer.{3}) 223 :=
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=12) rfl)) (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=12) rfl))) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  hasNilG

theorem hasNext3 : Knows.{9} (Fusion.climb.{3}) 65 :=
  prependDevice (castBand (l:=nextMaps.{3} port4 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=13) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{3} port4 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=13) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{3} port4 port5) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=13) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{3} port4 port5) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=13) rfl)) <|
  hasNilG

theorem hasMove33 : Knows.{9} (Fusion.exchange.{3,3}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,3} port4 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=17) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,3} port4 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=17) rfl)) <|
  hasNilG

theorem hasMove34 : Knows.{9} (Fusion.exchange.{3,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,4} port4 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=23) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,4} port4 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=23) rfl)) <|
  hasNilG

theorem hasMove35 : Knows.{9} (Fusion.exchange.{3,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,5} port4 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=30) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,5} port4 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=30) rfl)) <|
  hasNilG

theorem hasMove36 : Knows.{9} (Fusion.exchange.{3,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,6} port4 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=38) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,6} port4 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=38) rfl)) <|
  hasNilG

theorem hasMove37 : Knows.{9} (Fusion.exchange.{3,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,7} port4 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=46) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,7} port4 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=46) rfl)) <|
  hasNilG

theorem hasLocal4 : Knows.{9} (Fusion.layer.{4}) 223 :=
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=18) rfl)) (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=18) rfl))) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  hasNilG

theorem hasNext4 : Knows.{9} (Fusion.climb.{4}) 65 :=
  prependDevice (castBand (l:=nextMaps.{4} port5 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=19) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{4} port5 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=19) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{4} port5 port6) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=19) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{4} port5 port6) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=19) rfl)) <|
  hasNilG

theorem hasMove44 : Knows.{9} (Fusion.exchange.{4,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{4,4} port5 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=24) rfl)) <|
  prependDevice (castBand (l:=upMaps.{4,4} port5 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=24) rfl)) <|
  hasNilG

theorem hasMove45 : Knows.{9} (Fusion.exchange.{4,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{4,5} port5 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=31) rfl)) <|
  prependDevice (castBand (l:=upMaps.{4,5} port5 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=31) rfl)) <|
  hasNilG

theorem hasMove46 : Knows.{9} (Fusion.exchange.{4,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{4,6} port5 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=39) rfl)) <|
  prependDevice (castBand (l:=upMaps.{4,6} port5 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=39) rfl)) <|
  hasNilG

theorem hasMove47 : Knows.{9} (Fusion.exchange.{4,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{4,7} port5 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=47) rfl)) <|
  prependDevice (castBand (l:=upMaps.{4,7} port5 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=47) rfl)) <|
  hasNilG

end
end Dovetail.Code
