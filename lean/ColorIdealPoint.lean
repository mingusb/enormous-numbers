import ColorStone

namespace TreeColors
open Classical
noncomputable section
namespace Stone
open Maximal Alphabet

abbrev Region := Family Point
def must (S : Region) : Point := fun p => ∀ U, S U → U p
structure Compact (S : Region) : Prop where
  some : ∃ U, S U
  pure : ∀ {U}, S U → Pure U
  closed : ∀ {U}, accepts (must S) U → S U

def Restrict (S : Region) (F : Point) : Region := fun U => S U ∧ Sub F U
def Part (B S : Region) :=
  Compact S ∧ ∀ {U V}, S U ∨ B U → S V → S (prod U V)

variable {A B S : Region} {F U V W : Point}

theorem compactOf (e : ∃ U, accepts F U) : Compact (accepts F) :=
  ⟨e,fun {_} h => h.1,fun {_} h => ⟨h.1,fun _ b => h.2 (fun _ a => a.2 b)⟩⟩

theorem Compact.restrict (s : Compact S) (a : S U) (e : Sub F U) : Compact (Restrict S F) := by
  refine ⟨⟨U,a,e⟩,fun {_} h => s.pure h.1,fun {_} h => ?_⟩
  exact ⟨s.closed ⟨h.1,fun p t => h.2 (fun V v => t V v.1)⟩,
    fun p t => h.2 (fun _ v => v.2 t)⟩

theorem smallest (s : Part B S) : ∃ A, Part B A ∧ Sub A S ∧
    ∀ T, Part B T → Sub T A → Sub A T := by
  let set := fun (D : Region) (U : Point) => S U ∧ ¬D U
  let P := fun D => Part B (set D)
  have lim : ∀ C, Chain C → (∀ D, C D → P D) → P (union C) := by
    intro C c e
    have singleton : ∃ U, set (union C) U := by
      let F := fun p => must S p ∨ ∃ D, C D ∧ must (set D) p
      have j : jointly F := by
        intro l h
        have find : ∃ D, (C D ∨ D = (fun _ => False)) ∧ ∀ p ∈ l, must (set D) p := by
          induction l with
          | nil => exact ⟨_,.inr rfl,by simp⟩
          | cons p l ih =>
            obtain ⟨D,u,r⟩ := ih (fun _ b => h _ (List.mem_cons_of_mem _ b))
            rcases h _ List.mem_cons_self with y|⟨E,q,v⟩
            · exact ⟨D,u,List.forall_mem_cons.mpr ⟨fun _ a => y _ a.1,r⟩⟩
            have le : Sub D E ∨ Sub E D := by
              rcases u with a|rfl
              · exact c a q
              exact .inl (fun _ x => False.elim x)
            rcases le with m|m
            · exact ⟨E,.inl q,List.forall_mem_cons.mpr
                ⟨v,fun _ b _ a => r _ b _ ⟨a.1,fun k => a.2 (m k)⟩⟩⟩
            exact ⟨D,u,List.forall_mem_cons.mpr
              ⟨fun _ a => v _ ⟨a.1,fun k => a.2 (m k)⟩,r⟩⟩
        obtain ⟨D,hD,m⟩ := find
        have z : ∃ U, set D U := by
          rcases hD with a|rfl
          · exact (e D a).1.some
          obtain ⟨U,t⟩ := s.1.some
          exact ⟨_,t,id⟩
        obtain ⟨U,t⟩ := z
        have u := s.1.pure t.1
        exact u.some (u.inter (fun _ h => m _ h _ t))
      obtain ⟨U,u,g⟩ := extend j
      refine ⟨U,s.1.closed ⟨u,fun _ p => g (.inl p)⟩,?_⟩
      rintro ⟨D,b,t⟩
      exact ((e D b).1.closed (U:=U) ⟨u,fun p v => g (.inr ⟨D,b,v⟩)⟩).2 t
    refine ⟨⟨singleton,fun {_} a => s.1.pure a.1,?_⟩,?_⟩
    · intro U u
      refine ⟨s.1.closed ⟨u.1,fun _ p => u.2 (fun _ b => p _ b.1)⟩,?_⟩
      rintro ⟨D,b,v⟩
      exact ((e D b).1.closed (U:=U) ⟨u.1,fun _ p =>
        u.2 (fun _ a => p _ ⟨a.1,fun q => a.2 ⟨D,b,q⟩⟩)⟩).2 v
    intro U V a v
    refine ⟨s.2 (a.imp_left And.left) v.1,?_⟩
    rintro ⟨D,b,t⟩
    have cast {W} (h : set (union C) W) : set D W := ⟨h.1,fun q => h.2 ⟨D,b,q⟩⟩
    exact ((e D b).2 (a.imp_left cast) (cast v)).2 t
  obtain ⟨D,d,m⟩ := maximal P lim
  refine ⟨set D,d,fun _ t => t.1,?_⟩
  intro T t h U u
  let E := fun V => ¬ T V
  have eq : set E = T := funext (fun V => propext
    ⟨fun a => Classical.byContradiction a.2,fun a => ⟨(h a).1,fun f => f a⟩⟩)
  exact Classical.byContradiction (fun b => u.2 (m E (by unfold P;rw [eq];exact t)
    (fun _ q w => (h w).2 q) b))

end Stone

end
end TreeColors
