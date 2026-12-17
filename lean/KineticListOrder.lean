import KineticPlanScore

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_List_Sublist {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.Sublist (A i)) (10000000*u0 + 10000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h3 := zA.down h1
    let h4 := h3.list
    let h6 := h3.down h4
    let h7 := h6.list
    let h10 := h7.arr (h7.arr (Area.prop.localize h4.plus))
    let h11 := h10.here
    let h12 := h6.down h10
    let h13 := Live.nil h12
    let h16 := h12.list
    let h18 := h12.down h16
    let h19 := h18.list
    let h21 := h18.down h19
    let h25 := ((h11.down h16).down h19).down h21
    let h27 := ((h16.here).down h19).down h21
    let h28 := h25.call h27
    let h29 := (h19.here).down h21
    let h30 := h28.call h29
    let h33 := (Live.cons (h21.down h21)).call (h21.here)
    let h34 := h33.call h29
    let h51 := (h11.call (((h1.here).down h4).down h10)).call ((h4.here).down h10)
    let h52 := (h16.every (h19.every (h21.every (h30.imp ((h25.call (h33.call h27)).call h34))))).imp h51
    let h54 := ((h11.call h13).call h13).imp ((h16.every (h19.every (h21.every (h30.imp (h28.call h34))))).imp h52)
    refine Live.congr (h1.lam (h4.lam (h10.every h54))) ?_
    intro i
    funext b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@List.Sublist (A i)) (@List.Sublist.slnil (A i)) (@List.Sublist.cons (A i))
        (@List.Sublist.cons_cons (A i))
    intro m r h0 h1 h2
    induction m with
    | @slnil => exact h0
    | @cons x0 x1 x2 _x3 ih0 => exact h1 x0 x1 x2 ih0
    | @cons_cons x0 x1 x2 _x3 ih0 => exact h2 x0 x1 x2 ih0
  omega

theorem Live.sim_List_Perm {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.Perm (A i)) (10000000*u0 + 10000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h3 := zA.down h1
    let h4 := h3.list
    let h6 := h3.down h4
    let h7 := h6.list
    let h10 := h7.arr (h7.arr (Area.prop.localize h4.plus))
    let h11 := h10.here
    let h12 := h6.down h10
    let h13 := Live.nil h12
    let h16 := h12.here
    let h17 := h12.down h12
    let h18 := h17.list
    let h20 := h17.down h18
    let h21 := h20.list
    let h22 := h21.here
    let h23 := h11.down h12
    let h25 := (h23.down h18).down h21
    let h26 := (h18.here).down h21
    let h33 := (Live.cons (h20.down h21)).call ((h16.down h18).down h21)
    let h40 := h18.every (h21.every (((h25.call h26).call h22).imp ((h25.call (h33.call h26)).call (h33.call h22))))
    let h43 := h17.down h17
    let h44 := h43.list
    let h45 := h44.here
    let h49 := Live.cons (h43.down h44)
    let h51 := h49.call ((h17.here).down h44)
    let h54 := h49.call ((h16.down h17).down h44)
    let h61 := h44.every ((((h23.down h17).down h44).call (h51.call (h54.call h45))).call (h54.call (h51.call h45)))
    let h64 := h12.list
    let h66 := h12.down h64
    let h67 := h66.list
    let h70 := (h66.down h67).list
    let h71 := h70.here
    let h74 := ((h11.down h64).down h67).down h70
    let h77 := h74.call (((h64.here).down h67).down h70)
    let h78 := (h67.here).down h70
    let h87 := h64.every (h67.every (h70.every ((h77.call h78).imp (((h74.call h78).call h71).imp (h77.call h71)))))
    let h93 := h87.imp ((h11.call (((h1.here).down h4).down h10)).call ((h4.here).down h10))
    let h97 := h10.every (((h11.call h13).call h13).imp ((h12.every h40).imp ((h12.every (h17.every h61)).imp h93)))
    refine Live.congr (h1.lam (h4.lam h97)) ?_
    intro i
    funext b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@List.Perm (A i)) (@List.Perm.nil (A i)) (@List.Perm.cons (A i)) (@List.Perm.swap (A i))
        (@List.Perm.trans (A i))
    intro m r h0 h1 h2 h3
    induction m with
    | @nil => exact h0
    | @cons x0 x1 x2 _x3 ih0 => exact h1 x0 x1 x2 ih0
    | @swap x0 x1 x2 => exact h2 x0 x1 x2
    | @trans x0 x1 x2 _x3 _x4 ih0 ih1 => exact h3 x0 x1 x2 ih0 ih1
  omega

theorem Live.sim_List_Pairwise {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.Pairwise (A i)) (10000000*u0 + 10000000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h5 := zA.down h3
    let h6 := h5.list
    let h8 := h5.down h6
    let h11 := (h8.list).arr (Area.prop.localize h6.plus)
    let h12 := h11.here
    let h13 := h8.down h11
    let h17 := h13.down h13
    let h18 := h17.list
    let h19 := h18.here
    let h20 := h17.down h18
    let h21 := h20.here
    let h32 := (h13.here).down h18
    let h35 := (((((((h3.here).down h6).down h11).down h13).down h18).down h20).call (h32.down h20)).call h21
    let h39 := (h12.down h13).down h18
    let h45 := (h39.call h19).imp (h39.call (((Live.cons h20).call h32).call h19))
    let h47 := h18.every ((h20.every ((((Live.mem (h20.down h20)).call (h19.down h20)).call h21).imp h35)).imp h45)
    let h53 := h11.every ((h12.call (Live.nil h13)).imp ((h13.every h47).imp (h12.call ((h6.here).down h11))))
    refine Live.congr (h3.lam (h6.lam h53)) ?_
    intro i
    funext b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@List.Pairwise (A i) b1) (@List.Pairwise.nil (A i) b1) (@List.Pairwise.cons (A i) b1)
    intro m r h0 h1
    induction m with
    | @nil => exact h0
    | @cons x0 x1 x2 _x3 ih0 => exact h1 x0 x1 x2 ih0
  omega

end
end Kinetic
