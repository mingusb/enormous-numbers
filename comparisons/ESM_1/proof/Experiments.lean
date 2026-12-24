import Returns


/- CoinTrees107 -/
namespace ReturnLaw.Fair
open TreeColors ReturnLaw.Transfer

inductive Tree (α : Type) where
  | stop (answer : α)
  | toss (tails heads : Tree α)
variable {α : Type}

def height : Tree α → Nat
  | .stop _ => 0
  | .toss l r => max (height l) (height r) + 1

/-- An early answer ignores the remaining coin flips. The fallback on
empty input to an internal node is unreachable under the height bound. -/
def run : Tree α → Tape → α
  | .stop a, _ => a
  | .toss l r, bits =>
    if bits.headD false then run r bits.tail else run l bits.tail

def table (b : Nat) (t : Tree α) := (words b).map (run t)

theorem entries (b : Nat) (t : Tree α) : (table b t).length = 2^b := by
  rw [table, List.length_map, wordsLength]

theorem splitTable (b : Nat) (l r : Tree α) :
    table (b+1) (.toss l r) = table b l ++ table b r := by
  simp [table, words, List.map_map, Function.comp_def, run]

/-- Compile any ordered deck of the right size into a toss tree. -/
theorem build (b : Nat) {ys : List α} (h : ys.length = 2^b) :
    ∃ t : Tree α, height t ≤ b ∧ table b t = ys := by
  induction b generalizing ys with
  | zero =>
    rw [Nat.pow_zero, List.length_eq_one_iff] at h
    obtain ⟨a,rfl⟩ := h
    exact ⟨.stop a, Nat.le_refl _, rfl⟩
  | succ b ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨l,hl,el⟩ := ih (ys := ys.take (2^b)) (by rw [List.length_take]; omega)
    obtain ⟨r,hr,er⟩ := ih (ys := ys.drop (2^b)) (by rw [List.length_drop]; omega)
    refine ⟨.toss l r, Nat.succ_le_succ (Nat.max_le.mpr ⟨hl,hr⟩), ?_⟩
    rw [splitTable, el, er, List.take_append_drop]

def full (ns : List Nat) (b : Nat) : Prop :=
  ∃ t : Tree Ticket, height t ≤ b ∧ Exact (pool ns) (table b t)

def lastOnly (ns : List Nat) (b : Nat) : Prop :=
  ∃ t : Tree Bool, height t ≤ b ∧
    hits (pool ns) allHome * 2^b = hits (table b t) id * (pool ns).length

theorem fullSizeIff (ns : List Nat) (b : Nat) :
    full ns b ↔ Feasible ns (2^b) := by
  constructor
  · rintro ⟨t,_,h⟩
    exact ⟨_,h,entries b t⟩
  · rintro ⟨ys,e,h⟩
    obtain ⟨t,l,w⟩ := build b h
    exact ⟨t,l,w.symm ▸ e⟩

theorem finalSizeIff (ns : List Nat) (b : Nat) :
    lastOnly ns b ↔ Terminal ns (2^b) := by
  constructor
  · rintro ⟨t,_,h⟩
    refine ⟨Nat.pow_pos (by decide),_,?_,h⟩
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (entries b t))
  · intro term
    obtain ⟨ys,e,h⟩ := (oneQuestion ns _).mp term
    obtain ⟨t,l,w⟩ := build b (ys := ys.map allHome) (by rw [List.length_map,h])
    refine ⟨t,l,?_⟩
    rw [w, hitsMap, ← h]
    exact e.2 _

theorem bitPrice (ns : List Nat) (b : Nat) :
    (full ns b ↔ cost ns ≤ b) ∧ (lastOnly ns b ↔ cost ns ≤ b) := by
  have c : Feasible ns (2^b) ↔ cost ns ≤ b := by
    rw [complete]
    constructor
    · rintro ⟨p,d⟩
      exact (Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_dvd p d)
    · intro le
      exact ⟨Nat.pow_pos (by decide), Nat.pow_dvd_pow _ le⟩
  exact ⟨(fullSizeIff ns b).trans c,
    (finalSizeIff ns b).trans ((oneQuestion ns _).trans c)⟩
end ReturnLaw.Fair
namespace ReturnLaw.Fair

/-- Count the actual reads. Unlike a padded path, a leaf costs no tosses. -/
def paid : Tree Bool → Tape → Nat
  | .stop _, _ => 0
  | .toss _ _, [] => 0
  | .toss l _, false :: bs => paid l bs + 1
  | .toss _ r, true :: bs => paid r bs + 1

def volume (b : Nat) (t : Tree Bool) : Nat := ((words b).map (paid t)).sum

private theorem tick (xs : List Tape) (t : Tree Bool) :
    (xs.map fun s => paid t s + 1).sum = (xs.map (paid t)).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem atLeaf (b : Nat) (c : Bool) : volume b (.stop c) = 0 := by
  unfold volume
  generalize words b = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,paid,ih]

theorem splitCost (b : Nat) (l r : Tree Bool) :
    volume (b+1) (.toss l r) = 2^(b+1) + volume b l + volume b r := by
  unfold volume
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map]
  simp only [Function.comp_def, paid, tick, wordsLength, Nat.pow_succ]
  omega

/-- At least one path goes all the way down. At level i on that path,
at least a fraction 1 / 2^i of the tapes have to read the next toss. -/
theorem longest (t : Tree Bool) : 2 * 2^height t ≤ volume (height t) t + 2 := by
  induction t with
  | stop x => rw [height, atLeaf]; decide
  | toss l r hl hr =>
    rw [height, splitCost, Nat.pow_succ]
    rcases Nat.le_total (height l) (height r) with h|h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega

/-- Construct an answer with k successful tapes out of 2^b. At most one
branch of each toss can lead to another toss. -/
def oneBranch : Nat → Nat → Tree Bool
  | 0, k => .stop (decide (k = 1))
  | b+1, k =>
    if k ≤ 2^b then .toss (.stop false) (oneBranch b k)
    else .toss (.stop true) (oneBranch b (k - 2^b))

private theorem no (b : Nat) : hits (table b (.stop false)) id = 0 := by
  rw [table, hitsMap]
  exact hitsNone fun _ _ => by simp [run]

private theorem yes (b : Nat) : hits (table b (.stop true)) id = 2^b := by
  rw [table,hitsMap, hitsAll, wordsLength]
  intro x _
  rfl

theorem branchCount (b k : Nat) (bound : k ≤ 2^b) :
    height (oneBranch b k) = b ∧ hits (table b (oneBranch b k)) id = k ∧
    volume b (oneBranch b k) + 2 = 2 * 2^b := by
  induction b generalizing k with
  | zero =>
    rw [Nat.pow_zero] at bound
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl <;> decide
  | succ b ih =>
    rw [Nat.pow_succ] at bound
    rw [oneBranch,Nat.pow_succ]
    split
    · next h =>
      obtain ⟨ht,ct,vol⟩ := ih k h
      rw [height,height,ht, Nat.zero_max,splitTable,hitsAppend,no,Nat.zero_add,ct,
          splitCost,atLeaf,Nat.pow_succ]
      omega
    · next h =>
      obtain ⟨ht,ct,vol⟩ := ih (k - 2^b) (by omega)
      rw [height,height,ht,Nat.zero_max,splitTable,hitsAppend,yes,ct,
          splitCost,atLeaf,Nat.pow_succ]
      omega

/-- Agreement with the endpoint event, evaluated on the actual height. -/
def agrees (ns : List Nat) (t : Tree Bool) : Prop :=
  hits (pool ns) allHome * 2^height t = hits (table (height t) t) id * (pool ns).length

/-- The fraction (2m - 2)/m is attained and is no larger than the
mean of any admissible tree. All denominators are positive. -/
def BestMean (ns : List Nat) (m : Nat) : Prop :=
  0 < m ∧
  (∃ t, agrees ns t ∧ 2^height t = m ∧ volume (height t) t = 2*m-2) ∧
  ∀ u, agrees ns u → (2*m-2) * 2^height u ≤ volume (height u) u * m

private theorem compareRates {m q v : Nat} (hm : 0 < m) (hmq : m ≤ q)
    (h : 2*q ≤ v+2) : (2*m-2) * q ≤ v*m := by
  have a := Nat.mul_le_mul_right m h
  rw [Nat.add_mul, Nat.mul_right_comm 2 q m] at a
  have b : 2*m*q = (2*m-2)*q + 2*q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ 2*m)]
  omega

theorem meanMinimum (ns : List Nat) : BestMean ns (price ns) := by
  have h := (leastPrice ns).2.1
  rw [optimum] at h ⊢
  obtain ⟨p,k,hk,eq⟩ := h
  obtain ⟨dep,count,used⟩ := branchCount (cost ns) k hk
  refine ⟨p,⟨oneBranch (cost ns) k,?_,?_,?_⟩,?_⟩
  · rw [agrees,dep,count,eq]
  · rw [dep]
  · rw [dep]; omega
  · intro u hu
    have low := ((bitPrice ns _).2.mp ⟨u,Nat.le_refl _,hu⟩)
    exact compareRates p (Nat.pow_le_pow_right (by decide) low) (longest u)

/-- The number in the catalogue is the exact denominator parameter:
the least expected cost of the final bit is 2 - 2/A_107. -/
theorem mean107 : BestMean ReturnLaw.Transfer.bank TreeColors.hundredSeventhEntry :=
  meanMinimum ReturnLaw.Transfer.bank

private theorem compareParameters {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : (2*m-2)*n ≤ (2*n-2)*m) : m ≤ n := by
  have a : 2*m*n = (2*m-2)*n + 2*n := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ 2*m)]
  have b : 2*n*m = (2*n-2)*m + 2*m := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ 2*n)]
  rw [Nat.mul_right_comm 2 n m] at b
  omega

private theorem leastParameter {ns : List Nat} {m n : Nat}
    (h : BestMean ns m) (g : BestMean ns n) : m ≤ n := by
  obtain ⟨t,e,a,b⟩ := g.2.1
  have p := h.2.2 t e
  rw [a,b] at p
  exact compareParameters h.1 g.1 p

theorem identifies (ns : List Nat) (m : Nat) : BestMean ns m ↔ m = price ns := by
  have h := meanMinimum ns
  exact ⟨fun p => Nat.le_antisymm (leastParameter p h) (leastParameter h p),
    fun e => e.symm ▸ h⟩

theorem identifies107 (m : Nat) :
    BestMean ReturnLaw.Transfer.bank m ↔ m = TreeColors.hundredSeventhEntry :=
  identifies _ m

/-- Extra depth would force a strictly higher average. -/
theorem bestDepth {ns : List Nat} {t : Tree Bool} (e : agrees ns t)
    (h : volume (height t) t * price ns ≤ (2*price ns-2)*2^height t) :
    height t = cost ns := by
  have p : 0 < 2^height t := Nat.pow_pos (by decide)
  have a := Nat.mul_le_mul_right (price ns)
    (show 2 * 2^height t - 2 ≤ volume (height t) t from
      Nat.sub_le_iff_le_add.mpr (longest t))
  have l := compareParameters p (leastPrice ns).2.2.1 (Nat.le_trans a h)
  rw [optimum] at l
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l)
    ((bitPrice ns _).2.mp ⟨t,Nat.le_refl _,e⟩)
end ReturnLaw.Fair

/- Terminal -/
namespace Enormous
open TreeColors ReturnLaw ReturnLaw.Transfer
attribute [local irreducible] hundredSixthEntry hundredSeventhEntry ReturnLaw.first

/-- For every natural number representable strictly below the second depth,
one additional wire suffices after constructing U and the numeral in parallel. -/
theorem wireBound {x : Nat} (room : 128 * 47 < first) (hx : x < first) :
    2 ^ PlotScale.unit x ≤ hundredSeventhEntry := by
  have w := callNat (represent Dovetail.Code.hasUnit) (numeral x)
  unfold hundredSeventhEntry
  exact priceAt w (Nat.succ_le_of_lt (Nat.max_lt.mpr ⟨room, hx⟩))

/-- The first depth makes room for the short program and for the input. -/
theorem terminalBound (ha : 256 ≤ hundredSixthEntry) :
    2 ^ PlotScale.unit hundredSixthEntry ≤ hundredSeventhEntry := by
  have s : 13 ≤ 2 ^ (2 ^ hundredSixthEntry) :=
    Nat.le_trans (Nat.le_trans (by decide : 13 ≤ 256) ha)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self))
  have room : 128*47 < first :=
    Nat.lt_of_lt_of_le (by decide : 128 * 47 < 2 ^ 13)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) s) firstBound)
  exact wireBound room firstLarger

theorem terminal (ha : 256 ≤ hundredSixthEntry) :
    PlotScale.unit hundredSixthEntry < hundredSeventhEntry :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (terminalBound ha)
end Enormous

/- Sampling -/
namespace Enormous
open ReturnLaw ReturnLaw.Fair ReturnLaw.Transfer TreeColors.PlotScale

/-- Every internal vertex has at most one internal child. -/
def Comb : Tree Bool → Prop
  | .stop _ => True
  | .toss l r => (height l = 0 ∧ Comb r) ∨ (height r = 0 ∧ Comb l)

/-- A subtree of an experiment with a sufficient supply of coins
costs nothing precisely when it stops at its root. -/
theorem free {b : Nat} {t : Tree Bool} (h : height t ≤ b) :
    volume b t = 0 ↔ height t = 0 := by
  cases t with
  | stop c => simp [atLeaf,height]
  | toss l r =>
    cases b with
    | zero => simp [height] at h
    | succ b =>
      have p : 0 < (2:Nat)^(b+1) := Nat.pow_pos (by decide)
      rw [height,splitCost]
      omega

theorem comb0 {t : Tree Bool} (h : height t = 0) : Comb t := by
  cases t <;> simp_all [Comb,height]

/-- The total number of reads for a fixed height is minimized exactly by combs. -/
theorem equality (t : Tree Bool) :
    volume (height t) t + 2 = 2 * 2^height t ↔ Comb t := by
  induction t with
  | stop c => simp [Comb, height, atLeaf]
  | toss l r il ir =>
    rw [height,splitCost,Nat.pow_succ,Comb]
    rcases Nat.le_total (height l) (height r) with h|h
    · rw [Nat.max_eq_right h]
      have z := free h
      have b := longest r
      constructor
      · intro e
        exact .inl ⟨z.mp (by omega),ir.mp (by omega)⟩
      · rintro (⟨f,c⟩ | ⟨f,_⟩)
        · have := z.mpr f
          have := ir.mpr c
          omega
        · have := z.mpr (by omega)
          have := ir.mpr (comb0 f)
          omega
    · rw [Nat.max_eq_left h]
      have z := free h
      have b := longest l
      constructor
      · intro e
        exact .inr ⟨z.mp (by omega),il.mp (by omega)⟩
      · rintro (⟨f,_⟩ | ⟨f,c⟩)
        · have := z.mpr (by omega)
          have := il.mpr (comb0 f)
          omega
        · have := z.mpr f
          have := il.mpr c
          omega

/-- This criterion assumes only that the tree gives the right probability. -/
theorem minimizing {ns : List Nat} {t : Tree Bool} (valid : agrees ns t) :
    volume (height t) t * price ns ≤ (2*price ns-2)*2^height t ↔
    height t = cost ns ∧ Comb t := by
  have pos : 0 < 2^height t := Nat.pow_pos (by decide)
  constructor
  · intro h
    have ht := bestDepth valid h
    refine ⟨ht, (equality t).mp ?_⟩
    rw [optimum, ← ht] at h
    have bound := Nat.le_of_mul_le_mul_right h pos
    have opp := longest t
    omega
  · rintro ⟨ht,form⟩
    have eq := (equality t).mpr form
    rw [optimum, ← ht, show 2 * 2 ^ height t - 2 = volume (height t) t by omega]
    exact Nat.le_refl _
end Enormous
