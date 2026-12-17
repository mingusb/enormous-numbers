import HarmonicsContext

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}

theorem Form.truth : Form Flag 0 := ready (j:=.flag) (by simp [bases])
theorem Form.bit : Form (fixedAt Bool) 0 := ready (j:=.bit) (by simp [bases])
theorem Form.num : Form Clock 0 := ready (j:=.time) (by simp [bases])
theorem Form.obj : Form varying 0 := ready (j:=.free) (by simp [bases])
theorem Form.fam : Form (fixedAt Type) 0 := ready (j:=.domain) (by simp [bases])
theorem Form.element : Form (fixedAt Point.{0}) 0 := ready (j:=.small) (by simp [bases])
theorem Form.classOf : Form (fixedAt (Type 1)) 0 := ready (j:=.family) (by simp [bases])
theorem Form.member : Form (fixedAt Point.{1}) 0 := ready (j:=.member) (by simp [bases])
theorem Form.space : Form (fixedAt (Type 2)) 0 := ready (j:=.space) (by simp [bases])
theorem Form.point : Form (fixedAt Point.{2}) 0 := ready (j:=.point) (by simp [bases])

theorem Gate.test {z : ∀ Y, I Y → F Y} (s : Gate (F:=F) e x n) (t : Gate (F:=F) e z m) :
    Gate (F:=Flag) e (fun Y i => x Y i = z Y i) (max n m + 2) :=
  fun _ h => ((s h).is (t h)).grow (by omega)

theorem Gate.logic (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => ¬(p Y i ∨ q Y i)) (max n m+2) := by
  have f : Fed (I:=bundle Flag Flag) (F:=Flag) (fun _ v => ¬(v.1 ∨ v.2)) 0 :=
    primitive (b:=nor) (by simp [fixed])
  exact ((a.pair b).link f).grow (by omega)

theorem Gate.neg (a : Gate (F:=Flag) e p n) :
    Gate (F:=Flag) e (fun Y i => ¬p Y i) (n+2) :=
  ((a.logic a).grow (by omega : max n n+2 ≤ n+2)).congr fun _ _ => by simp

theorem Gate.or (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => p Y i ∨ q Y i) (max n m+4) :=
  (a.logic b).neg.congr fun _ _ => propext not_not

theorem Gate.and (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => p Y i ∧ q Y i) (max n m+4) := by
  apply Gate.grow
  · exact (a.neg.logic b.neg).congr fun _ _ => by simp
  omega

theorem Gate.imp (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => p Y i → q Y i) (max n m+6) := by
  apply Gate.grow
  · exact (a.neg.or b).congr fun _ _ => propext or_iff_not_imp_left |>.trans (by simp)
  omega

theorem Gate.iff (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => p Y i ↔ q Y i) (max n m+2) :=
  (a.test b).congr fun _ _ => propext ⟨fun h => h ▸ Iff.rfl,propext⟩

theorem Gate.trueVal (e : Desk I) : Gate (F:=Flag) e (fun _ _ => True) 2 :=
  Gate.source (v:=fun _ => True) e (primitive (b:=onFlag) (by simp [fixed]))

theorem Form.every {g : ∀ Y, I Y × F Y → Prop} (d : Form F k)
    (s : Gate (F:=Flag) (e.with d) g n) :
    Gate (F:=Flag) e (fun Y i => ∀ x : F Y, g Y (i,x)) (n+k+6) := by
  let a := d.abstract Form.truth s
  let b := d.abstract Form.truth (Gate.trueVal (e.with d))
  apply Gate.grow
  · exact (a.test b).congr fun _ _ => by simp [funext_iff]
  omega

theorem Form.some {g : ∀ Y, I Y × F Y → Prop} (d : Form F k)
    (s : Gate (F:=Flag) (e.with d) g n) :
    Gate (F:=Flag) e (fun Y i => ∃ x : F Y, g Y (i,x)) (n+k+10) := by
  apply Gate.grow
  · exact (d.every s.neg).neg.congr fun _ _ => by simp
  omega

end
end Harmonics
