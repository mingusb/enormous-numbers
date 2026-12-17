import CaucusBridge

namespace Caucus
open Classical
noncomputable section

open Tickets (Digits Valuation Display)

def readPage.{i} (p : Page.{i}) : Digits.{i} :=
  ⟨p.owner,p.other,p.archive,p.target,p.send,p.keys false,p.keys true⟩

def formOf.{i} (d : Digits.{i}) : Page.{i} :=
  ⟨d.x,d.y,d.output,d.op,d.tail,fun b => if b then d.second else d.first⟩

def project (f : Form) : Valuation :=
  ⟨unfoldPath (f.name false),unfoldPath (f.name true),f.balance false,f.balance true,
    readPage f.a,readPage f.b,readPage f.c,readPage f.d⟩

def complete (v : Valuation) : Form :=
  ⟨fun b => convert (if b then v.r else v.l),fun b => if b then v.n else v.m,
    formOf v.u,formOf v.v,formOf v.w,formOf v.z⟩

theorem realization (v) : project (complete v) = v := by
  simp only [project,complete,Bool.false_eq_true,↓reduceIte,restore]
  rfl

def transcribe (f : Display) : Field := fun z => convert (f (project z))

def contains (a : List Display) (b : List Field) := ∀ f ∈ a, transcribe f ∈ b

theorem contains.add {a b u v} (p : contains a b) (q : contains u v) :
    contains (a++u) (b++v) := by
  intro f h
  rcases List.mem_append.mp h with g|g
  · exact List.mem_append_left _ (p _ g)
  exact List.mem_append_right _ (q _ g)

theorem indexed {A : Type u} (read : A → List Dossier) (k : Form → A) {f : Display}
    {n : Nat} (i : Nat) (h : i < n)
    (e : ∀ z, convert (f (project z)) = ((read (k z))[i]?).getD (mark 0)) :
    transcribe f ∈ lens read n k :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr h,funext fun z => (e z).symm⟩

theorem numerical :
    contains [Valuation.l,Valuation.r,fun a => Tickets.numeral a.m,fun a => Tickets.numeral a.n,
        fun a => Tickets.numeral (a.m+1),fun a => Tickets.numeral (a.m+a.n),
        fun a => Tickets.numeral (a.m*a.n)]
      (lens account 12 (fun x => x)) := by
  intro f h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact indexed _ _ 0 (by decide) fun z => inverse _
  · exact indexed _ _ 1 (by decide) fun z => inverse _
  · exact indexed _ _ 2 (by decide) fun z => encodeNumber _
  · exact indexed _ _ 3 (by decide) fun z => encodeNumber _
  · exact indexed _ _ 8 (by decide) fun z => encodeNumber _
  · exact indexed _ _ 4 (by decide) fun z => encodeNumber _
  exact indexed _ _ 5 (by decide) fun z => encodeNumber _

theorem official : contains (Tickets.fixed.map (fun a _ => a)) (publicFields.map (fun x _ => x)) := by
  intro f h
  obtain ⟨x,g,rfl⟩ := List.mem_map.mp h
  refine List.mem_map.mpr ⟨convert x,?_,rfl⟩
  simp only [Tickets.fixed,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Tickets.numeral,Tickets.kind0,Tickets.kind1,Tickets.kind2,Tickets.kind3,
      Tickets.glyph0,Tickets.glyph1,Tickets.glyph2,Tickets.glyph3,Tickets.glyph4,leaf]
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

end
end Caucus
