import ColorOrientation

namespace TreeColors
noncomputable section
namespace Octahedron

def sphere : Nat → Test Atom → Bool
  | 0,p => p []
  | d+1,p => sphere d (fun t => p ((d,true)::t) ^^ p ((d,false)::t))

theorem sumRule (d) (p q) :
    sphere d (fun t => p t ^^ q t) = (sphere d p ^^ sphere d q) := by
  induction d generalizing p q with
  | zero => rfl
  | succ d ih =>
    rw [sphere,sphere,sphere,← ih]
    congr 1
    funext t
    exact four ..

theorem none (d) : sphere d (fun _ => false) = false := by
  have h := sumRule d (fun _ => false) (fun _ => false)
  simpa using h

theorem invariant (d) (p) : sphere d (fun t => p (t.map flip)) = sphere d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [sphere,sphere,← ih (fun t => p ((d,true)::t) ^^ p ((d,false)::t))]
    congr 1
    funext t
    exact Bool.xor_comm _ _

theorem closed (d) (p) : sphere d (boundary p) = false := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    have e (t) : (boundary p ((d,true)::t) ^^ boundary p ((d,false)::t)) =
        (boundary (cone (d,true) p) t ^^ boundary (cone (d,false) p) t) := by
      rw [boundary,boundary,four,Bool.xor_self,Bool.false_xor]
    rw [sphere,funext e,sumRule,ih,ih]
    rfl

def bounded (d : Nat) (l : Side) := ∀ a ∈ l, a.1 < d
def valid (d : Nat) (l : Side) := bounded d l ∧ (l.map Prod.fst).Nodup

theorem add (d) {v l} (h : valid d l) : valid (d+1) ((d,v)::l) := by
  refine ⟨?_,?_⟩
  · intro a m
    rcases List.mem_cons.mp m with rfl|w
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (h.1 _ w)
  rw [List.map_cons,List.nodup_cons]
  refine ⟨?_,h.2⟩
  intro p
  obtain ⟨x,r,s⟩ := List.mem_map.mp p
  have t := h.1 _ r
  exact Nat.ne_of_lt t s

theorem seen {d p q} (h : sphere d p ≠ sphere d q) :
    ∃ t, valid d t ∧ p t ≠ q t := by
  induction d generalizing p q with
  | zero => exact ⟨[],by simp [valid,bounded],h⟩
  | succ d ih =>
    rw [sphere,sphere] at h
    obtain ⟨l,v,r⟩ := ih h
    by_cases e : p ((d,true)::l) = q ((d,true)::l)
    · exact ⟨_,add d (v:=false) v,fun s => r (by rw [e,s])⟩
    exact ⟨_,add d v,e⟩

variable {d m : Nat} {F : Side → Atom}

structure MapRule (F : Side → Atom) (d m : Nat) : Prop where
  odd : ∀ a l, F ((a::l).map flip) = flip (F (a::l))
  size : ∀ l, valid d l → l ≠ [] → (F l).1 < m
  keep : ∀ l, valid d l → ∀ t, t.Sublist l → t ≠ [] → (F l).1 = (F t).1 → F l = F t

theorem portion {l t} (v : valid d l) (h : t.Sublist l) : valid d t :=
  ⟨fun a p => v.1 a (h.subset p),(h.map _).nodup v.2⟩

theorem original {l v y} (h : Flag F l v) (a : y ∈ v) :
    ∃ t, t.Sublist l ∧ t ≠ [] ∧ y = F t := by
  induction h with
  | done => contradiction
  | @more l t v ne sub _ ih =>
    rcases List.mem_cons.mp a with rfl|w
    · exact ⟨_,List.Sublist.refl _,ne,rfl⟩
    obtain ⟨u,r,p,e⟩ := ih w
    exact ⟨_,r.trans sub,p,e⟩

theorem consistent (u : MapRule F d m) {l v} (h : Flag F l v) (a : valid d l) :
    clean v := by
  induction h with
  | done => simp [clean]
  | @more l t v ne sub e ih =>
    have q (x) (w : x ∈ v) (p : (F l).1 = x.1) : F l = x := by
      obtain ⟨s,b,c,rfl⟩ := original e w
      exact u.keep _ a _ (b.trans sub) c p
    intro x r y s p
    rcases List.mem_cons.mp r with rfl|r <;> rcases List.mem_cons.mp s with rfl|s
    · rfl
    · exact q _ s p
    · exact (q _ r p.symm).symm
    exact ih (portion a sub) _ r _ s p

theorem opposite (u : MapRule F d m) (n) {l} (v : valid d l) :
    (subdivide F (n+1) (index (n+1)) l ^^
      subdivide F (n+1) (index (n+1)) (l.map flip)) = boundary (subdivide F n (index n)) l := by
  rw [equivariant u.odd,← linear,← chainMap]
  apply Classical.byContradiction
  intro h
  obtain ⟨t,p,_,q⟩ := support h
  exact q (antipodal n (consistent u p v))

theorem degree (u : MapRule F d m) {j} (h : j ≤ d) :
    sphere j (subdivide F j (index j)) = true := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let P := subdivide F (j+1) (index (j+1))
    let Q := subdivide F j (index j)
    change sphere j (fun l => P ((j,true)::l) ^^ P ((j,false)::l)) = true
    rw [sumRule,← invariant j (fun l => P ((j,false)::l)),← sumRule]
    have g : sphere j (fun l => P ((j,true)::l) ^^ P ((j,false)::l.map flip)) =
        sphere j (fun l => boundary Q ((j,true)::l)) := by
      apply Classical.byContradiction
      intro e
      obtain ⟨t,v,r⟩ := seen e
      have a := add j (v:=true) v
      have b : valid d ((j,true)::t) := ⟨fun x p => Nat.lt_of_lt_of_le (a.1 x p) h,a.2⟩
      exact r (opposite u j b)
    rw [g,show (fun l => boundary Q ((j,true)::l)) =
        (fun l => Q l ^^ boundary (cone (j,true) Q) l) from funext fun _ => by rw [boundary],
        sumRule,closed,Bool.xor_false]
    exact ih (by omega)

theorem tucker (u : MapRule F d m) : d ≤ m := by
  have h := degree u (Nat.le_refl _)
  obtain ⟨l,r,p⟩ := seen (show sphere d (subdivide F d (index d)) ≠ sphere d (fun _ => false)
    by rw [h,none];decide)
  have p : subdivide F d (index d) l ≠ subdivide F d (fun _ => false) l := by rw [null];exact p
  obtain ⟨t,e,c,v⟩ := support p
  have a := distinct (show index d t = true by simpa using v)
  have q := consistent u e r
  have b : (t.map Prod.fst).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun x y ne eq => ne (q _ x _ y eq)) a)
  have w : t.map Prod.fst ⊆ List.range m := by
    intro x y
    obtain ⟨z,g,rfl⟩ := List.mem_map.mp y
    obtain ⟨s,l,n,rfl⟩ := original e g
    exact List.mem_range.mpr (u.size _ (portion r l) n)
  simpa [c] using b.length_le_of_subset w

end Octahedron

end
end TreeColors
