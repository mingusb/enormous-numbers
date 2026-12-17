import FlatSimple

namespace FlatTables
open Classical Census Harmonics
noncomputable section

def call := triple fun f x y => f.1 = hom x.1 y.1 ∧ observed f.2 x.2 y.2

def blank := single fun M _ x =>
  ∃ a V, (∀ Q, closed M Q → Q a V) ∧ x = (many a,embedTwo ([] : List V))

def moreWords := triple fun x s t =>
  s.1 = many x.1 ∧ t.1 = many x.1 ∧ appendable x.2 s.2 t.2

theorem readCall : pull call = action := by
  apply three
  rintro M ⟨c,f⟩ ⟨a,x⟩ ⟨b,y⟩
  constructor
  · rintro ⟨h,g,e,v⟩
    have t : c = .arrow a b := tagInj h
    subst c
    have u : f = g := eq_of_heq (Sigma.mk.inj e).2
    have s : g x = y := v
    refine ⟨a,b,f,x,rfl,rfl,?_⟩
    rw [u,s]
  rintro ⟨i,j,q,v,e,w,r⟩
  cases e
  cases w
  cases r
  exact ⟨rfl,_,rfl,rfl⟩

theorem readBlank : pull blank = emptyList := by
  apply one
  · simp [emptyList]
  intro M z x r
  constructor
  · rintro ⟨a,V,h,g⟩
    obtain ⟨i,rfl,rfl⟩ := h _ (exactTypes M)
    have t : x = ⟨.series i,[]⟩ := letterInj g
    exact ⟨_,_,congrArg (·::r) t⟩
  rintro ⟨a,_,e⟩
  rw [(List.cons.inj e).1]
  exact ⟨tag a,Space M a,fun _ q => hasShape q a,rfl⟩

theorem readWords : pull moreWords = joins := by
  apply three
  rintro M ⟨a,x⟩ ⟨b,s⟩ ⟨c,t⟩
  constructor
  · rintro ⟨h,g,l,e,w⟩
    have u : b = .series a := tagInj h
    have v : c = .series a := tagInj g
    subst b c
    have i : s = l := eq_of_heq (Sigma.mk.inj e).2
    have j : t = x::l := eq_of_heq (Sigma.mk.inj w).2
    subst s t
    exact ⟨_,_,_,rfl,rfl,rfl⟩
  rintro ⟨i,v,q,e,w,r⟩
  cases e
  cases w
  cases r
  exact ⟨rfl,rfl,_,rfl,rfl⟩

def basic :=
  [identity,call,raised,zero,nextTo,lit,owner,ownerUp,blank,moreWords]

theorem readAll : basic.map pull = atoms := by
  simp only [basic,List.map_cons,List.map_nil,readEq,readCall,readTruth,readZero,readNext,
    readBit,readOwner,readUp,readBlank,readWords,atoms]

end
end FlatTables
