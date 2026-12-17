import ColorDescent

namespace TreeColors
open Classical
noncomputable section
namespace PET

variable {X : Type} {F : Family} {p : Poly}

def Fan (F : Family) (C : Int → X) (x : Int) (t : Nat) (c : X) :=
  ∀ q ∈ F, q ≠ nilp → C (x+q t) = c

def Win (F : Family) (C : Int → X) (W : List Int) (k : Nat) :=
  ∃ x ∈ W, ∃ t, 2 ≤ t ∧ t ≤ k ∧ Fan F C x t (C x)

def Finds (F : Family) := ∀ (X : Type) (L : List X),
  ∃ (W : List Int) (k : Nat), ∀ C : Int → X, (∀ z, C z ∈ L) → Win F C W k

def Many (F : Family) (r : Nat) (C : Int → X) (W : List Int) (k : Nat) :=
  ∃ x ∈ W, ∃ l : List X, l.Nodup ∧ l.length = r ∧
    ∀ c ∈ l, ∃ t, 2 ≤ t ∧ t ≤ k ∧ Fan F C x t c

def offsets (F : Family) (W : List Int) (k : Nat) :=
  W.flatMap fun x => F.flatMap fun q => (List.range (k+1)).map (fun h => x + q h)

def expand (U W : List Int) (p : Poly) (m : Nat) :=
  U.flatMap fun y => W.flatMap fun x => (List.range (m+1)).map (fun r => y+x-p r)

theorem joins {U W m y x t} (a : y ∈ U) (b : x ∈ W) (e : t ≤ m) :
    y+x-p t ∈ expand U W p m :=
  List.mem_flatMap.mpr ⟨y,a,List.mem_flatMap.mpr
    ⟨x,b,List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),rfl⟩⟩⟩

theorem table {W k y s} {C : Int → X}
    (g : Fan (crop F p k) (fun u => (offsets F W k).map (fun w => C (u+w)))
      y s ((offsets F W k).map (fun w => C (y+w))))
    {x : Int} (a : x ∈ W) {q} (b : q ∈ F) (v : q ≠ nilp) {h} (e : h ≤ k) :
    C (y+x-p s + q (s+h)) = C (y+(x+q h)) := by
  let u := sub (shift q h) p
  have t : y+x-p s+q (s+h) = y+u s+(x+q h) := by
    unfold u sub shift
    omega
  rw [t]
  by_cases z : u = nilp
  · rw [z];simp [nilp]
  have l := g u (member.mpr ⟨q,b,v,h,e,rfl⟩) z
  exact List.map_inj_left.mp l _ (List.mem_flatMap.mpr ⟨x,a,List.mem_flatMap.mpr
    ⟨q,b,List.mem_map.mpr ⟨h,List.mem_range.mpr (by omega),rfl⟩⟩⟩)

theorem focus (originF : ∀ q ∈ F, q 0 = 0) (v : p 0 = 0)
    (step : ∀ k, Finds (crop F p k)) (L : List X) (r : Nat) :
    ∃ W k, ∀ C : Int → X, (∀ z, C z ∈ L) → Win F C W k ∨ Many F r C W k := by
  induction r with
  | zero =>
    exact ⟨[0],0,fun C _ => .inr ⟨0,by simp,[],by simp,rfl,by simp⟩⟩
  | succ r ih =>
    obtain ⟨W,k,b⟩ := ih
    let A := offsets F W k
    obtain ⟨U,m,a⟩ := step k (List X) (words L A.length)
    refine ⟨expand U W p m,m+k,?_⟩
    intro C col
    let D := fun y => A.map (fun w => C (y+w))
    have h (y) : D y ∈ words L A.length := by
      apply wordsMem (by simp [D])
      intro c j
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp j
      exact col _
    obtain ⟨y,e,s,t,l,g⟩ := a D h
    have keep (x) (u : x ∈ W) : y+x ∈ expand U W p m := by
      simpa only [v,Int.sub_zero] using joins (p:=p) e u (Nat.zero_le m)
    rcases b (fun x => C (y+x)) (fun _ => col _) with
      ⟨x,u,z,j,d,w⟩ | ⟨x,u,cs,f,len,o⟩
    · refine .inl ⟨_,keep x u,z,j,by omega,?_⟩
      intro q b p
      rw [Int.add_assoc]
      exact w q b p
    by_cases z : C (y+x) ∈ cs
    · obtain ⟨t,j,d,w⟩ := o _ z
      refine .inl ⟨_,keep x u,t,j,by omega,?_⟩
      intro q b p
      rw [Int.add_assoc]
      exact w q b p
    refine .inr ⟨_,joins e u l,C (y+x)::cs,List.nodup_cons.mpr ⟨z,f⟩,
      by rw [List.length_cons,len],?_⟩
    intro c b
    rcases List.mem_cons.mp b with rfl|j
    · refine ⟨s,t,by omega,?_⟩
      intro q h v
      simpa only [Nat.add_zero,originF q h,Int.add_zero] using
        table (C:=C) (F:=F) (p:=p) g u h v (Nat.zero_le k)
    obtain ⟨i,w,d,a⟩ := o _ j
    refine ⟨s+i,by omega,by omega,?_⟩
    intro q h v
    exact (table (C:=C) (F:=F) (p:=p) g u h v d).trans (a _ h v)

theorem trivial (e : ∀ q ∈ F, q = nilp) : Finds F := by
  intro X L
  exact ⟨[0],2,fun C _ => ⟨0,by simp,2,by decide,by decide,
    fun q b t => False.elim (t (e _ b))⟩⟩

theorem key {d} (e : small d F) : Finds F := by
  apply principle d _ _ F e
  constructor
  · exact fun _ t => trivial t
  intro A h p v step
  by_cases z : ∃ q ∈ A, q ≠ nilp
  · obtain ⟨q,u,t⟩ := z
    intro X L
    obtain ⟨W,k,b⟩ := focus (fun r l => origin (h _ l)) (origin v) step L (L.length+1)
    refine ⟨W,k,fun C f => ?_⟩
    rcases b C f with w|⟨x,_,l,n,r,g⟩
    · exact w
    have s : l.length ≤ L.length := by
      apply n.length_le_of_subset
      intro c a
      obtain ⟨i,_,_,d⟩ := g c a
      rw [← d _ u t]
      exact f _
    omega
  exact trivial (fun q l => Classical.byContradiction (fun w => z ⟨q,l,w⟩))

theorem powers (r : Nat) : Finds ((List.range r).map power) := by
  apply key (d:=r)
  intro p h
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp h
  exact widen (monomial _) (List.mem_range.mp u)

end PET

end
end TreeColors
