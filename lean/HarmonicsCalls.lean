import HarmonicsLinks

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}

theorem Fed.lam {g : ∀ Y, I Y × F Y → G Y}
    (h : Fed (I:=bundle I F) (F:=G) g n) :
    Fed (I:=I) (F:=wires F G) (fun Y i a => g Y (i,a)) (n+1) :=
  stockCurry (i:=jack I) (j:=jack F) (t:=jack G) h

theorem Form.plug (s : Form (wires F G) n) :
    Fed (I:=bundle (wires F G) F) (F:=G) (fun _ v => v.1 v.2) (n+1) := by
  let a := jack F
  let b := jack G
  have z := available.fit s (b:=Harmonics.plug a b) List.mem_cons_self
  change stocked ⟨tensor (.map a b) a,b,fun Y v =>
    code G Y (raw G Y (v.1 (code F Y (raw F Y v.2))))⟩ _
  simp only [raw,code,Pass.forth]
  exact z


theorem Fed.ap {g : ∀ Y, I Y → F Y → G Y}
    (p : Fed (I:=I) (F:=wires F G) g n) (s : Fed (I:=I) (F:=F) x m) :
    Fed (I:=I) (F:=G) (fun Y i => g Y i (x Y i)) (max n m+2) :=
  ((p.pair s).link p.dst.plug).grow (by omega)

theorem Form.left (s : Form (bundle F G) n) :
    Fed (I:=bundle F G) (F:=F) (fun _ v => v.1) (n+1) := by
  change stocked ⟨tensor (jack F) (jack G),jack F,fun Y v => code F Y (raw F Y v.1)⟩ _
  simp only [raw,code,Pass.forth]
  exact available.fit s (b:=first (jack F) (jack G)) List.mem_cons_self

theorem Form.right (s : Form (bundle F G) n) :
    Fed (I:=bundle F G) (F:=G) (fun _ v => v.2) (n+1) := by
  change stocked ⟨tensor (jack F) (jack G),jack G,fun Y v => code G Y (raw G Y v.2)⟩ _
  simp only [raw,code,Pass.forth]
  exact available.fit s (b:=second (jack F) (jack G))
    (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Fed.first {g : ∀ Y, I Y → F Y × G Y} (s : Fed (I:=I) (F:=bundle F G) g n) :
    Fed (I:=I) (F:=F) (fun Y i => (g Y i).1) (n+2) :=
  (s.link s.dst.left).grow (by omega)

theorem Fed.second {g : ∀ Y, I Y → F Y × G Y} (s : Fed (I:=I) (F:=bundle F G) g n) :
    Fed (I:=I) (F:=G) (fun Y i => (g Y i).2) (n+2) :=
  (s.link s.dst.right).grow (by omega)

end
end Harmonics
