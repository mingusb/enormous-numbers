import DovetailDiagonal

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem hasLocal0 : Knows.{9} (Fusion.layer.{0}) 223 :=
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)) (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl))) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  hasNilG

theorem hasNext0 : Knows.{9} (Fusion.climb.{0}) 65 :=
  prependDevice (castBand (l:=nextMaps.{0} port1 port2) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{0} port1 port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{0} port1 port2) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{0} port1 port2) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl)) <|
  hasNilG

theorem hasMove00 : Knows.{9} (Fusion.exchange.{0,0}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,0} port1 port1) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=2) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,0} port1 port1) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)) <|
  hasNilG

theorem hasMove01 : Knows.{9} (Fusion.exchange.{0,1}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,1} port1 port2) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=5) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,1} port1 port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=5) rfl)) <|
  hasNilG

theorem hasMove02 : Knows.{9} (Fusion.exchange.{0,2}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,2} port1 port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=9) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,2} port1 port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=9) rfl)) <|
  hasNilG

theorem hasMove03 : Knows.{9} (Fusion.exchange.{0,3}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,3} port1 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=14) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,3} port1 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=14) rfl)) <|
  hasNilG

theorem hasMove04 : Knows.{9} (Fusion.exchange.{0,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,4} port1 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=20) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,4} port1 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=20) rfl)) <|
  hasNilG

theorem hasMove05 : Knows.{9} (Fusion.exchange.{0,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,5} port1 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=27) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,5} port1 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=27) rfl)) <|
  hasNilG

theorem hasMove06 : Knows.{9} (Fusion.exchange.{0,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,6} port1 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=35) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,6} port1 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=35) rfl)) <|
  hasNilG

theorem hasMove07 : Knows.{9} (Fusion.exchange.{0,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,7} port1 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=43) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,7} port1 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=43) rfl)) <|
  hasNilG

theorem hasLocal1 : Knows.{9} (Fusion.layer.{1}) 223 :=
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=3) rfl)) (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=3) rfl))) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  hasNilG

theorem hasNext1 : Knows.{9} (Fusion.climb.{1}) 65 :=
  prependDevice (castBand (l:=nextMaps.{1} port2 port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{1} port2 port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{1} port2 port3) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{1} port2 port3) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=4) rfl)) <|
  hasNilG

theorem hasMove11 : Knows.{9} (Fusion.exchange.{1,1}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,1} port2 port2) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=6) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,1} port2 port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=6) rfl)) <|
  hasNilG

theorem hasMove12 : Knows.{9} (Fusion.exchange.{1,2}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,2} port2 port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=10) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,2} port2 port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=10) rfl)) <|
  hasNilG

theorem hasMove13 : Knows.{9} (Fusion.exchange.{1,3}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,3} port2 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=15) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,3} port2 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=15) rfl)) <|
  hasNilG

theorem hasMove14 : Knows.{9} (Fusion.exchange.{1,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,4} port2 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=21) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,4} port2 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=21) rfl)) <|
  hasNilG

theorem hasMove15 : Knows.{9} (Fusion.exchange.{1,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,5} port2 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=28) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,5} port2 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=28) rfl)) <|
  hasNilG

theorem hasMove16 : Knows.{9} (Fusion.exchange.{1,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,6} port2 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=36) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,6} port2 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=36) rfl)) <|
  hasNilG

theorem hasMove17 : Knows.{9} (Fusion.exchange.{1,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,7} port2 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=44) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,7} port2 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=44) rfl)) <|
  hasNilG

end
end Dovetail.Code
