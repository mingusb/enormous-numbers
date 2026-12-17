import ColorArrowRows

namespace TreeColors
noncomputable section
namespace ChorusCode
open Wave

abbrev Book := Nat → Seq
def dot (m : Nat) (x y : Seq) := sum (fun j => x j*y j) m
def admits (m k : Nat) (a : Book) :=
  (∀ i, i < k → a i 0 = 1) ∧
  (∀ i j, i < k → j < m → a i j = 1 ∨ a i j = -1) ∧
  ∀ i l, i < l → l < k → dot m (a i) (a l) ≤ 0
def pack (m) := peak (fun k => ∃ a, admits m k a)
def room (n) := pack (2^Echo.result n)
end ChorusCode

def seventySixthEntry := ChorusCode.room seventyFifthEntry

namespace ChorusCode
open Wave

def col (a : Book) (k : Nat) (j : Nat) := sum (fun i => a i j) k

theorem switch (g : Nat → Seq) (m k : Nat) :
    sum (fun i => sum (g i) m) k = sum (fun j => sum (fun i => g i j) k) m := by
  induction k with
  | zero => simp [sum,constant]
  | succ k ih =>
    rw [sum,ih]
    simpa only [Int.one_mul,sum] using (linear (fun j => sum (fun i => g i j) k) (g k) 1 1 m).symm

theorem product (a : Book) (m k : Nat) (y : Seq) :
    dot m (col a k) y = sum (fun i => dot m (a i) y) k := by
  unfold dot
  rw [switch (fun i j => a i j*y j) m k]
  apply Wave.congr
  intro j _
  unfold col
  induction k with
  | zero => simp [sum]
  | succ k ih => rw [sum,sum,Int.add_mul,ih]

theorem energy {m k a} (h : admits m k a) (r) (e : r ≤ k) :
    dot m (col a r) (col a r) ≤ (r:Int)*m := by
  induction r with
  | zero => simp [dot,col,sum,constant]
  | succ r ih =>
    have q : dot m (col a r) (a r) ≤ 0 := by
      rw [product]
      have z := sumLe (f:=fun i => dot m (a i) (a r)) (g:=fun _ => 0) (a:=r)
        (fun i g => h.2.2 i r g e)
      simpa only [constant,Int.mul_zero] using z
    have w : dot m (col a (r+1)) (col a (r+1)) =
        dot m (col a r) (col a r) + 2*dot m (col a r) (a r) + m := by
      unfold dot
      let A := fun j => col a r j * col a r j
      let B := fun j => col a r j * a r j
      have t := linear A B 1 2 m
      have u := linear (fun j => 1*A j + 2*B j) (fun _ => 1) 1 1 m
      rw [t,constant] at u
      simp only [Int.one_mul,Int.mul_one] at u
      refine Eq.trans (Wave.congr ?_) u
      intro j l
      have y : col a (r+1) j = col a r j + a r j := rfl
      dsimp [A,B]
      rw [y]
      rcases h.2.1 r j e l with b|b <;> rw [b] <;> grind
    specialize ih (by omega)
    rw [w,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem upper {m k a} (p : 0 < m) (h : admits m k a) : k ≤ m := by
  have u : col a k 0 = k := by
    have t := Wave.congr (f:=fun i => a i 0) (g:=fun _ => 1) (a:=k) (fun i l => h.1 i l)
    simpa [constant,col] using t
  have v (j) (l : 0 < j) : (k:Int)*k ≤ dot j (col a k) (col a k) := by
    unfold dot
    induction j with
    | zero => omega
    | succ j ih =>
      rw [sum]
      by_cases z : j=0
      · subst j;simp [sum,u]
      have q := Modes.square (col a k j)
      specialize ih (by omega)
      omega
  have c := Int.le_trans (v m p) (energy h k (Nat.le_refl _))
  by_cases l : k=0
  · omega
  have := Int.le_of_mul_le_mul_left c (by omega : (0:Int)<k)
  omega

def sign (i : Nat) : Int := if i%2=0 then 1 else -1
def row : Nat → Book
  | 0,_,_ => 1
  | d+1,i,j =>
    if j < 2^d then row d (i/2) j
    else sign i * row d (i/2) (j-2^d)

theorem head (d i) : row d i 0 = 1 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => rw [row,ite_eq_left (Nat.two_pow_pos _),ih]

theorem binary (d i j) : row d i j = 1 ∨ row d i j = -1 := by
  induction d generalizing i j with
  | zero => exact Or.inl rfl
  | succ d ih =>
    rw [row]
    split
    · exact ih _ _
    rcases ih (i/2) (j-2^d) with u|u <;> rw [u] <;> unfold sign <;> split <;> decide

theorem pair (d i l) :
    dot (2^(d+1)) (row (d+1) i) (row (d+1) l) =
      (1+sign i*sign l)*dot (2^d) (row d (i/2)) (row d (l/2)) := by
  let f := fun j => row d (i/2) j * row d (l/2) j
  let g := fun j => row (d+1) i j * row (d+1) l j
  have p : sum g (2^d) = sum f (2^d) := by
    apply Wave.congr
    intro j h
    simp only [g,f,row,ite_eq_left h]
  have q : sum (fun j => g (2^d+j)) (2^d) = sign i*sign l * sum f (2^d) := by
    have u := linear f (fun _ => 0) (sign i*sign l) 0 (2^d)
    simp only [Int.zero_mul,Int.add_zero] at u
    refine Eq.trans (Wave.congr ?_) u
    intro j _
    have a : ¬2^d+j < 2^d := by omega
    simp only [g,f,row,ite_eq_right a,Nat.add_sub_cancel_left]
    grind
  change sum g (2^(d+1)) = _ * sum f (2^d)
  rw [Nat.pow_succ,Nat.mul_two,Wave.split,p,q,Int.add_mul,Int.one_mul]

theorem perpendicular {d i j : Nat} (a : i < j) (b : j < 2^d) :
    dot (2^d) (row d i) (row d j) = 0 := by
  induction d generalizing i j with
  | zero => simp at b;omega
  | succ d ih =>
    rw [pair]
    rw [Nat.pow_succ] at b
    by_cases e : i/2 < j/2
    · rw [ih e (by omega),Int.mul_zero]
    have z : 1+sign i*sign j = 0 := by
      unfold sign;split <;> split <;> first | decide | omega
    rw [z,Int.zero_mul]

theorem sharp (d) : pack (2^d) = 2^d := by
  have t : admits (2^d) (2^d) (row d) :=
    ⟨fun i _ => head d i,fun i j _ _ => binary d i j,fun _ _ a b => Int.le_of_eq (perpendicular a b)⟩
  have u : ∀ k, (∃ a, admits (2^d) k a) → k ≤ 2^d :=
    fun _ h => upper (Nat.two_pow_pos d) h.choose_spec
  have g := hasPeak u ⟨_,_,t⟩
  exact Nat.le_antisymm (u _ g.1) (g.2 _ ⟨_,t⟩)

theorem lower {n} (h : 256 ≤ n) :
    repeatOp PlotScale.unit (Echo.depthMax n) n < room n := by
  rw [room,sharp]
  exact Nat.lt_trans (Echo.lower h) Nat.lt_two_pow_self
end ChorusCode

theorem seventyFifthLarge : 256 ≤ seventyFifthEntry :=
  Nat.le_trans seventyFourthLarge (Nat.le_of_lt seventyFifthWins)

namespace PlotScale
theorem seventySixthJump :
    repeatOp unit (Echo.depthMax seventyFifthEntry) seventyFifthEntry < seventySixthEntry :=
  ChorusCode.lower seventyFifthLarge
end PlotScale

theorem seventySixthWins : seventyFifthEntry < seventySixthEntry := by
  have h := seventyFifthLarge
  have a : seventyFifthEntry ≤ Signals.depth seventyFifthEntry := Signals.enough h _
  have b := Echo.deep h
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Echo.depthMax seventyFifthEntry))
    PlotScale.seventySixthJump

end
end TreeColors
