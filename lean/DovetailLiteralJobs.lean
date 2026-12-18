import DovetailArrays

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem prependDevice {v : Message} {l : Fusion.Medium} {m k}
    (x : Knows.{9} v m) (h : Knows.{9} l k) :
    Knows.{9} (Fusion.emit v :: l) (15+m+k) := by
  have a := app99 (hasEmit.any home) (x.any home)
  have b := app99 (hasConsG.any home) a
  have q := app99 b (h.any home)
  exact q.budget (by omega)

theorem hasArithmeticR : Knows.{9} (Fusion.arithmetic) 243 :=
  prependDevice (castNum (List.mem_of_getElem? (i:=9) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=11) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=10) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=13) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=14) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=15) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=16) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=17) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=20) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=19) rfl)) <|
  prependDevice (app99 hasSpace hasTBool) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=2) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=1) rfl)) <|
  hasNilG

theorem hasSamplesR : Knows.{9} (Fusion.pureSamples) 177 :=
  prependDevice (castSmall (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castSmall (List.mem_of_getElem? (i:=2) rfl)) <|
  prependDevice (castSmall (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castSmall (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castSmall (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=21) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=2) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=3) rfl)) <|
  hasNilG

end
end Dovetail.Code
