import KineticKinds

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_Bracket_presents {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Bracket.presents (A i)) (10000000000000000000000000000000000000000*u0 + 10000000000000000000000000000000000000000) := by
  apply Live.bump
  · let h1 := Area.nat.localize e
    let h2 := h1.arr h1
    let h4 := h1.arr (h2.arr h2)
    let h6 := Area.nat.localize h4.plus
    let h8 := zA.down h4
    let h9 := (h6.arr h6).arr h8
    let h11 := h8.down h9
    let h12 := Area.nat.localize h9.plus
    let h14 := h11.arr (h12.arr h12)
    let h17 := h11.down h14
    let h20 := (Area.nat.localize h14.plus).arr (h17.arr (h17.arr h17))
    let h23 := h17.down h20
    let h26 := (Area.nat.localize h20.plus).arr ((h23.arr h23).arr h23)
    let h29 := h23.down h26
    let h31 := (Area.nat.localize h26.plus).arr (h29.arr h29)
    let h33 := Area.nat.localize h31.plus
    let h34 := h29.down h31
    let h37 := h33.arr ((h33.arr h34).arr h34)
    let h40 := h34.down h37
    let h41 := (Area.nat.localize h37.plus).arr h40
    let h43 := Area.nat.localize h41.plus
    let h44 := h40.down h41
    let h45 := h43.arr h43
    let h48 := h43.arr (h44.arr (h45.arr h45))
    let h49 := h48.here
    let h50 := Area.nat.localize h48.plus
    let h51 := h50.arr h50
    let h52 := h51.here
    let h58 := ((((((h14.here).down h20).down h26).down h31).down h37).down h41).down h48
    let h66 := (((((((h9.here).down h14).down h20).down h26).down h31).down h37).down h41).down h48
    let h72 := h44.down h48
    let h73 := h72.here
    let h74 := h58.down h72
    let h77 := (((h31.here).down h37).down h41).down h48
    let h79 := Live.nat 0 h72.plus
    let h86 := h50.here
    let h87 := h72.down h50
    let h88 := h87.here
    let h89 := h87.down h87
    let h90 := h89.here
    let h95 := (((((h20.here).down h26).down h31).down h37).down h41).down h48
    let h96 := h95.down h50
    let h97 := h96.down h87
    let h98 := h97.down h89
    let h99 := h86.down h87
    let h100 := h99.down h89
    let h101 := h98.call h100
    let h102 := h77.down h50
    let h108 := ((Built.add.localize h89.plus).call h100).call (Live.nat 1 h89.plus)
    let h110 := h88.down h89
    let h115 := (h101.call h110).call h90
    let h117 := h89.every (((h101.call ((((h102.down h87).down h89).call h108).call h110)).call h90).is h115)
    let h120 := h87.arr h87
    let h122 := h87.down h120
    let h123 := h122.here
    let h127 := (h86.down h120).down h122
    let h132 := ((((h26.here).down h31).down h37).down h41).down h48
    let h133 := h132.down h50
    let h137 := (h120.here).down h122
    let h139 := (((h96.down h120).down h122).call h127).call ((((h133.down h120).down h122).call h127).call h137)
    let h143 := ((h102.down h120).down h122).call h127
    let h150 := h50.every (h120.every (h122.every ((h139.call h123).is (h143.call (h137.call (h143.call h123))))))
    let h151 := h50.arr h72
    let h152 := h151.here
    let h154 := ((h37.here).down h41).down h48
    let h161 := Area.nat.localize h151.plus
    let h168 := h161.lam (((h58.down h151).down h161).call ((h152.down h161).call (h161.here)))
    let h170 := (h66.down h151).call ((Built.sim_Relative_cap.localize h151.plus).call h168)
    let h174 := (Area.nat.localize h50.plus).arr h87
    let h175 := h174.here
    let h176 := h154.down h50
    let h177 := h176.down h174
    let h179 := h86.down h174
    let h184 := (h177.call (((Built.add.localize h174.plus).call h179).call (Live.nat 1 h174.plus))).call h175
    let h187 := h87.down h174
    let h190 := h179.down h187
    let h192 := Area.nat.localize h187.plus
    let h201 := ((h175.down h187).down h192).call (h192.here)
    let h203 := (h187.here).down h192
    let h205 := h192.lam ((((((h96.down h174).down h187).down h192).call (h190.down h192)).call h201).call h203)
    let h209 := h184.is (((h133.down h174).call h179).call (h187.lam (((h177.down h187).call h190).call h205)))
    let h212 := (h41.here).down h48
    let h217 := h132.down h72
    let h219 := h72.down h72
    let h221 := h66.down h72
    let h222 := h221.down h219
    let h224 := Area.nat.localize h219.plus
    let h225 := h224.arr h224
    let h227 := h74.down h219
    let h229 := h95.down h72
    let h236 := (((h229.down h219).down h225).call (Live.nat 0 h225.plus)).call ((h73.down h219).down h225)
    let h241 := h225.lam ((h227.down h225).call (h236.call ((h222.down h225).call (h225.here))))
    let h245 := h222.call (((Built.sim_Scripts_book.localize h219.plus).call h241).call (h227.call (h219.here)))
    let h249 := (h132.call (Live.nat 1 h48.plus)).call (h72.lam ((h217.call h79).call (h219.lam h245)))
    let h251 := h212.down h50
    let h253 := (Built.add.localize h50.plus).call h86
    let h262 := (Built.add.localize h87.plus).call h99
    let h264 := h262.call (Live.nat 1 h87.plus)
    let h269 := Area.nat.localize h89.plus
    let h279 := ((Built.add.localize h269.plus).call (h100.down h269)).call (Live.nat 1 h269.plus)
    let h282 := ((h98.down h269).call h279).call (h110.down h269)
    let h286 := (((Live.sim_repeatOp ((h89.down h89).down h269)).call h282).call (h269.here)).call (h90.down h269)
    let h289 := h89.lam ((((h176.down h87).down h89).call h108).call (h269.lam h286))
    let h292 := (h133.call (h253.call (Live.nat 2 h50.plus))).call (h87.lam (((h133.down h87).call h264).call h289))
    let h295 := Area.nat.localize h72.plus
    let h296 := h295.arr h295
    let h297 := h296.here
    let h300 := Live.nat 0 h296.plus
    let h302 := h73.down h296
    let h305 := h74.down h296
    let h306 := h229.down h296
    let h313 := h219.down h296
    let h315 := h221.down h296
    let h320 := (Built.sim_Relative_full.localize h313.plus).call ((h305.down h313).call (h313.here))
    let h323 := ((h217.down h296).call h300).call (h313.lam ((h315.down h313).call h320))
    let h326 := h315.call h297
    let h327 := ((h306.call h300).call (((h306.call (Live.nat 1 h296.plus)).call h302).call h323)).call h326
    let h330 := h296.every ((((((h49.down h72).down h296).call h300).call h302).call h297).is (h305.call h327))
    let h332 := h49.down h50
    let h333 := h332.down h87
    let h343 := ((h97.call (h262.call (Live.nat 2 h87.plus))).call h88).call ((h251.down h87).call h99)
    let h355 := ((((((((h4.here).down h9).down h14).down h20).down h26).down h31).down h37).down h41).down h48
    let h362 := h50.every (((h355.down h50).call h86).is ((h332.call h86).call (h251.call h86)))
    let h363 := (h50.every (h87.every (((h333.call h264).call h88).is ((h333.call h99).call h343)))).and h362
    let h365 := (h50.every ((h251.call (h253.call (Live.nat 1 h50.plus))).is h292)).and ((h72.every h330).and h363)
    let h367 := (h50.every (h174.every h209)).and (((h212.call (Live.nat 0 h48.plus)).is h249).and h365)
    let h369 := h150.and ((h151.every ((((h154.down h151).call (Live.nat 0 h151.plus)).call h152).is h170)).and h367)
    let h370 := (h50.every (h87.every h117)).and h369
    let h371 := (h72.every ((h74.call (((h77.down h72).call h79).call h73)).is (h74.call h73))).and h370
    let h374 := h41.any (h48.any ((h51.every (((h58.down h51).call ((h66.down h51).call h52)).is h52)).and h371))
    exact (h4.lam (h9.any (h14.any (h20.any (h26.any (h31.any (h37.any h374)))))))
  omega

end
end Kinetic
