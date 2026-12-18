import DovetailMiddle

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem hasLocal5 : Knows.{9} (Fusion.layer.{5}) 223 :=
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=25) rfl)) (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=25) rfl))) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  hasNilG

theorem hasNext5 : Knows.{9} (Fusion.climb.{5}) 65 :=
  prependDevice (castBand (l:=nextMaps.{5} port6 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=26) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{5} port6 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=26) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{5} port6 port7) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=26) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{5} port6 port7) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=26) rfl)) <|
  hasNilG

theorem hasMove55 : Knows.{9} (Fusion.exchange.{5,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{5,5} port6 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=32) rfl)) <|
  prependDevice (castBand (l:=upMaps.{5,5} port6 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=32) rfl)) <|
  hasNilG

theorem hasMove56 : Knows.{9} (Fusion.exchange.{5,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{5,6} port6 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=40) rfl)) <|
  prependDevice (castBand (l:=upMaps.{5,6} port6 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=40) rfl)) <|
  hasNilG

theorem hasMove57 : Knows.{9} (Fusion.exchange.{5,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{5,7} port6 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=48) rfl)) <|
  prependDevice (castBand (l:=upMaps.{5,7} port6 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=48) rfl)) <|
  hasNilG

theorem hasLocal6 : Knows.{9} (Fusion.layer.{6}) 223 :=
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=33) rfl)) (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=33) rfl))) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  hasNilG

theorem hasNext6 : Knows.{9} (Fusion.climb.{6}) 65 :=
  prependDevice (castBand (l:=nextMaps.{6} port7 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=34) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{6} port7 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=34) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{6} port7 port8) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=34) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{6} port7 port8) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=34) rfl)) <|
  hasNilG

theorem hasMove66 : Knows.{9} (Fusion.exchange.{6,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{6,6} port7 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=41) rfl)) <|
  prependDevice (castBand (l:=upMaps.{6,6} port7 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=41) rfl)) <|
  hasNilG

theorem hasMove67 : Knows.{9} (Fusion.exchange.{6,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{6,7} port7 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=49) rfl)) <|
  prependDevice (castBand (l:=upMaps.{6,7} port7 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=49) rfl)) <|
  hasNilG

theorem hasLocal7 : Knows.{9} (Fusion.layer.{7}) 223 :=
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=42) rfl)) (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=42) rfl))) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  hasNilG

theorem hasMove77 : Knows.{9} (Fusion.exchange.{7,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{7,7} port8 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=50) rfl)) <|
  prependDevice (castBand (l:=upMaps.{7,7} port8 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=50) rfl)) <|
  hasNilG

end
end Dovetail.Code
