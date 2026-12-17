import ColorIncidence

namespace TreeColors
open Classical
noncomputable section
namespace Incidence
open Vectors Vertex

variable {n d : Nat} {v w : Board d} {f : Vertex → Vertex} {p : Rate}

structure Shuffle (d : Nat) (f : Vertex → Vertex) (p : Rate) : Prop where
  move : ∀ i, i < d → f (port i) = port (p i)
  range : ∀ i, i < d → p i < d
  inject : ∀ i j, i < d → j < d → p i = p j → i = j

theorem find (a : Match v w f) (g : heavy v) : ∃ p, Shuffle d f p := by
  let p := fun i => if h : i < d then choose (ports a g i h) else 0
  have q (i) (h : i < d) : f (port i) = port (p i) := by
    unfold p
    rw [dite_eq_left h]
    exact (choose_spec (ports a g i h)).2
  refine ⟨p,q,?_,?_⟩
  · intro i h
    unfold p
    rw [dite_eq_left h]
    exact (choose_spec (ports a g i h)).1
  intro i j r s e
  exact Vertex.port.inj (a.inj (port i) (port j) r s (by rw [q i r,q j s,e]))

theorem onto (u : Shuffle d f p) {j} (l : j < d) : ∃ i, i < d ∧ p i = j := by
  apply Classical.byContradiction
  intro h
  have q : (j :: (List.range d).map p).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_,?_⟩
    · intro e
      obtain ⟨i,t,r⟩ := List.mem_map.mp e
      exact h ⟨i,List.mem_range.mp t,r⟩
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    exact fun r t g e => Nat.ne_of_lt g (u.inject _ _ (List.mem_range.mp r) (List.mem_range.mp t) e)
  have r : j :: (List.range d).map p ⊆ List.range d := by
    intro i v
    rcases List.mem_cons.mp v with rfl|e
    · exact List.mem_range.mpr l
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (u.range x (List.mem_range.mp t))
  have t := q.length_le_of_subset r
  simp at t;omega

theorem reflect (a : Match v w f) (u : Shuffle d f p) {b c : Fin (2^d)}
    (h : ∀ i, i < d → b.val.testBit i = c.val.testBit (p i)) : v b ≤ w c := by
  apply capacity (x:=fun k => f (copy b.val k)) (y:=copy c.val)
  · intro k v'
    have l : allowed v (copy b.val k) := ⟨b.isLt,v'⟩
    have r := a.maps _ l
    cases o : f (copy b.val k) with
    | port j =>
      rw [o] at r
      obtain ⟨i,g,e⟩ := onto u (j:=j) r
      cases a.inj _ (port i) l g (by rw [o,u.move i g,e])
    | copy m t =>
      rw [o] at r
      obtain ⟨s,y⟩ := r
      have z : m = c.val := by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases q : j < d
        · obtain ⟨i,g,rfl⟩ := onto u q
          have t := a.edges (port i) _ g l
          rw [o,u.move i g] at t
          exact (Bool.eq_iff_iff.mpr t).symm.trans (h i g)
        have bnd := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt q)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s bnd),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c.isLt bnd)]
      subst m
      exact ⟨t,y,rfl⟩
  exact fun i j r s e => (Vertex.copy.inj (a.inj _ _ ⟨b.isLt,r⟩ ⟨b.isLt,s⟩ e)).2

theorem fixed (u : Shuffle d f p) (h : ∀ i, i < d → i ≤ p i) (j) (l : j < d) : p j = j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨i,t,e⟩ := onto u l
    have y := h i t
    rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with r|r
    · have := ih i r t;omega
    exact r ▸ e

def tag {d : Nat} (i : Fin d) : Fin (2^d) :=
  ⟨2^i.val,Nat.pow_lt_pow_right (by decide) i.isLt⟩
def block {n : Nat} (j : Fin (2^n)) : Fin (2^(n+2)) :=
  ⟨4*j.val+3,by rw [Nat.pow_add];have := j.isLt;omega⟩

def pack (v : Vec (2^n)) : Board (n+2) := fun t =>
  if h : ∃ i, tag i = t then n+3+(choose h).val
  else if q : ∃ j : Fin (2^n), block j = t then v (choose q) else 0

theorem anchor (v : Vec (2^n)) (i : Fin (n+2)) : pack v (tag i) = n+3+i.val := by
  unfold pack
  have q : ∃ j, tag j = tag i := ⟨i,rfl⟩
  rw [dite_eq_left q]
  have h : (choose q).val = i.val := by
    have e : 2^(choose q).val = 2^i.val := congrArg Fin.val (choose_spec q)
    rcases Nat.lt_trichotomy (choose q).val i.val with a|a|a
    · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) a)) e)
    · exact a
    exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) a)) e.symm)
  rw [h]

theorem dataCell (v : Vec (2^n)) (j : Fin (2^n)) : pack v (block j) = v j := by
  have q : ¬∃ i, tag i = block j := by
    rintro ⟨i,e⟩
    have r : 2^i.val = 4*j.val+3 := congrArg Fin.val e
    cases h : i.val with
    | zero => rw [h,Nat.pow_zero] at r;omega
    | succ a => rw [h,Nat.pow_succ] at r;omega
  have u : ∃ i, block i = block j := ⟨j,rfl⟩
  unfold pack
  rw [dite_eq_right q,dite_eq_left u]
  have e : 4*(choose u).val+3 = 4*j.val+3 := congrArg Fin.val (choose_spec u)
  rw [show choose u = j from Fin.ext (by omega)]

theorem packed {v w : Vec (2^n)} (e : embeds (pack v) (pack w)) : Fits v w := by
  obtain ⟨f,a⟩ := e
  have g : heavy (pack v) := by
    intro i h
    change n+2 < pack v (tag ⟨i,h⟩)
    rw [anchor];omega
  obtain ⟨p,u⟩ := find a g
  have up (i) (l : i < n+2) : i ≤ p i := by
    have r : pack v (tag ⟨i,l⟩) ≤ pack w (tag ⟨p i,u.range i l⟩) := by
      apply reflect a u
      intro j b
      simp only [tag,Nat.testBit_two_pow]
      by_cases y : i=j
      · subst j;simp
      have t : p i ≠ p j := fun z => y (u.inject _ _ l b z)
      simp [t,y]
    rw [anchor,anchor] at r
    exact Nat.le_of_add_le_add_left r
  intro j
  rw [← dataCell v j,← dataCell w j]
  exact reflect a u (fun i l => by rw [fixed u up _ l])

theorem cheap {v : Vec (2^n)} {i} (q : Box (n+i) v) : Box (2*(n+2)+i) (pack v) := by
  intro r
  unfold pack
  split
  · rename_i h
    have := (choose h).isLt
    omega
  split
  · exact Nat.le_trans (q _) (by omega)
  omega

theorem payload (n) : Vectors.run (2^n) n ≤ size n := by
  obtain ⟨x,p,g⟩ := (exactRun (2^n) n).1
  exact (best n).2 _ ⟨fun i => pack (x i),fun i l => cheap (p _ l),
    fun i j a b v => g _ _ a b (packed v)⟩

theorem extra {n} (h : 4 ≤ n) : arrows n (2^n-2) n < size n := by
  have := Nat.lt_two_pow_self (n:=n)
  have r := surplus (2^n-3) 0 n h
  rw [show 2^n-3+1 = 2^n-2 by omega,show 0+(2^n-3)+3 = 2^n by omega] at r
  exact Nat.lt_of_lt_of_le r (payload n)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < size n := by
  have := Nat.lt_two_pow_self (n:=n)
  have r := surplus (n-3) (2^n-n) n h
  rw [show n-3+1 = n-2 by omega,show 2^n-n+(n-3)+3 = 2^n by omega] at r
  exact Nat.lt_of_lt_of_le r (payload n)

end Incidence

theorem fiftyEighthLarge : 256 ≤ fiftyEighthEntry :=
  Nat.le_trans fiftySeventhLarge (Nat.le_of_lt fiftyEighthWins)

namespace PlotScale
theorem fiftyNinthJump : unit fiftyEighthEntry < fiftyNinthEntry :=
  Incidence.lower (Nat.le_trans (by decide) fiftyEighthLarge)
end PlotScale

theorem fiftyNinthWins : fiftyEighthEntry < fiftyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fiftyEighthLarge)) PlotScale.fiftyNinthJump

end
end TreeColors
