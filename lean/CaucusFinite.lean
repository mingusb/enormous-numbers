import CaucusElection

/-! Even a graph of unrestricted finite size can inspect only the
set of older ballots which pass. There are finitely many such sets. -/
namespace Caucus
open Classical
noncomputable section

def pool {A : Type u} : List A → List (List A)
  | [] => [[]]
  | a::s => let b := pool s; b.map (a :: ·) ++ b

def select {A : Type u} (l : List A) (p : A → Prop) := l.filter fun x => decide (p x)

variable {A : Type u} {x : A} {l : List A} {p : A → Prop}

theorem selected : x ∈ select l p ↔ x ∈ l ∧ p x := by simp [select]

theorem choiceIn (l : List A) (p : A → Prop) : select l p ∈ pool l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons a l ih =>
    rw [select,List.filter_cons,pool]
    by_cases h : p a
    · simp only [h,decide_true,ite_true]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    simp only [h,decide_false,Bool.false_eq_true,ite_false]
    exact List.mem_append_right _ ih

theorem rep {s : List A} (h : ∀ a ∈ s, a ∈ l) :
    ∃ w ∈ pool l, ∀ a, a ∈ w ↔ a ∈ s := by
  refine ⟨_,choiceIn l (fun x => x ∈ s),?_⟩
  exact fun a => selected.trans ⟨And.right,fun b => ⟨h _ b,b⟩⟩

theorem allRoles (j : Role) : j ∈ roles := by
  rcases j with _ | ⟨(_|_),(_|_)⟩ <;> simp [roles]

theorem startFinite : ∃ l : List Vote, ∀ p, ballot 0 p → p ∈ l := by
  refine ⟨(pool requests).map filed,?_⟩
  intro p h
  rw [ballot] at h
  obtain ⟨w,u,rfl⟩ := h
  obtain ⟨b,c,d⟩ := rep u
  refine List.mem_map.mpr ⟨_,c,?_⟩
  funext s
  simp only [filed,d]

def profileSet (l : List Vote) (t : Profile) := select l (fun f => f t)

def constantOn (l : List Vote) (p : Vote) :=
  ∀ s t, profileSet l s = profileSet l t → (p s ↔ p t)

def charts (l : List Vote) : List Vote :=
  (pool (pool l)).map fun b s => profileSet l s ∈ b

theorem charted {l : List Vote} {p : Vote} (h : constantOn l p) : p ∈ charts l := by
  refine List.mem_map.mpr ⟨_,choiceIn (pool l) (fun w => ∃ t, profileSet l t = w ∧ p t),?_⟩
  funext s
  apply propext
  rw [selected]
  exact ⟨fun ⟨_,t,e,u⟩ => (h t s e).mp u,fun v => ⟨choiceIn _ _,s,rfl,v⟩⟩

theorem full.change {r v s t} (e : ∀ i ∈ v, s i ↔ t i) (h : full r v s) : full r v t := by
  refine ⟨fun x u y a b c => h.1 _ u _ a ((e _ u).mpr b) ((e _ a).mpr c),?_⟩
  intro x c
  obtain ⟨i,b,d,f⟩ := h.2 x c
  exact ⟨i,b,d,(e _ b).mp f⟩

def support (v : Roster) (r : Conflict) (a : Nat → Vote) : Vote :=
  fun t => full r v (fun i => a i t)

theorem constantSupport {l : List Vote} {v r} {a : Nat → Vote} (h : ∀ i ∈ v, a i ∈ l) :
    constantOn l (support v r a) := by
  intro s t e
  have b : ∀ i ∈ v, a i s ↔ a i t := by
    intro i g
    have q : a i ∈ profileSet l s ↔ a i ∈ profileSet l t := by rw [e]
    simpa [profileSet,selected,h i g] using q
  exact ⟨full.change b,full.change fun i u => (b _ u).symm⟩

def survey (u : List Role) (p : Vote) : Vote :=
  fun s => ∀ t, district u s t → p t

theorem finite (k : Nat) : ∃ l : List Vote, ∀ p, ballot k p → p ∈ l := by
  induction k with
  | zero => exact startFinite
  | succ k ih =>
    obtain ⟨l,d⟩ := ih
    refine ⟨(pool roles).flatMap (fun u => (charts l).map (survey u)),?_⟩
    intro p h
    rw [ballot] at h
    obtain ⟨v,r,u,a,_,g,rfl⟩ := h
    obtain ⟨w,c,e⟩ := rep (s:=u) (fun j _ => allRoles j)
    refine List.mem_flatMap.mpr ⟨w,c,List.mem_map.mpr ⟨support v r a,
      charted (constantSupport fun i b => d _ (g i b)),?_⟩⟩
    funext s
    simp only [survey,support,session,district,e]

end
end Caucus
