import ColorRankPlay

namespace TreeColors
open Classical
noncomputable section
namespace Identity

inductive Tag
  | work (k : Nat)
  | ready | sweep | halt
open Tag
abbrev Word := List Nat
abbrev Item := Tag × Word × Word
abbrev Equation := Item × Item
abbrev Book := List Equation

def put (a b : Word) (x : Item) : Item :=
  (x.1,x.2.1 ++ a,x.2.2 ++ b)

def degree (x : Item) := x.2.1.length + 1 + x.2.2.length

def Apply (D : Book) (s t : Item) :=
  ∃ e ∈ D, ∃ a b, put a b e.1 = s ∧ put a b e.2 = t

abbrev Form := (Item → Int) → Int
def diff (s t : Item) : Form := fun f => f s - f t

/-- Integer linear combinations of contextual equations. -/
inductive Makes (D : Book) (b : Nat) : Form → Prop
  | zero : Makes D b (fun _ => 0)
  | atom {s t} : Apply D s t → degree s ≤ b → degree t ≤ b → Makes D b (diff s t)
  | lin {u v} (c : Int) : Makes D b u → Makes D b v → Makes D b (fun f => c*u f + v f)

def Small (n : Nat) (x : Item) :=
  x.1 ∈ ready :: sweep :: halt :: (List.range (2*n+1)).map work ∧
  ∀ a ∈ [x.2.1,x.2.2], a.length ≤ n+2 ∧ ∀ i ∈ a, i ≤ 2*n+1

def Fits (n) (D : Book) (p : Equation) :=
  D.length ≤ 6*n+4 ∧ ∀ e ∈ p::D, Small n e.1 ∧ Small n e.2

def First (n) (D : Book) (p : Equation) (b) :=
  Fits n D p ∧ Makes D b (diff p.1 p.2) ∧
    ∀ i, Makes D i (diff p.1 p.2) → b ≤ i

def width (n) := peak (fun b => ∃ D p, First n D p b)

end Identity

def fortyThirdEntry := Identity.width fortySecondEntry

namespace Identity
open Tag Rewrite
variable {D : Book} {s t : Item} {b : Nat}

theorem Makes.up {u} (m : Makes D b u) {r} (h : b ≤ r) : Makes D r u := by
  induction m with
  | zero => exact .zero
  | atom a i j => exact .atom a (Nat.le_trans i h) (Nat.le_trans j h)
  | lin c _ _ a d => exact .lin c a d

theorem telescope {k} (p : Path (Apply D) k s t) :
    ∃ b, Makes D b (diff s t) := by
  induction p with
  | stay =>
    have h (x) : diff x x = (fun _ => 0) := by funext;simp [diff]
    rw [h];exact ⟨0,.zero⟩
  | @via k a c z v _ ih =>
    obtain ⟨r,u⟩ := ih
    let m := degree a + degree c + r
    have g : Makes D m (diff a c) := .atom v (by unfold m;omega) (by unfold m;omega)
    have e : diff a z = (fun f => 1*diff a c f + diff c z f) := by
      funext f;unfold diff;omega
    rw [e]
    exact ⟨m,.lin 1 g (u.up (by unfold m;omega))⟩

theorem minimal {n p} (h : Fits n D p) (w : ∃ b, Makes D b (diff p.1 p.2)) :
    ∃ b, First n D p b := by
  obtain ⟨b,a,z⟩ := naturalsLeast _ w
  exact ⟨b,h,a,z⟩

theorem exactWidth (n) : Peak (fun b => ∃ D p, First n D p b) (width n) := by
  let A := ready :: sweep :: halt :: (List.range (2*n+1)).map work
  let W := words (List.range (2*n+2)) (n+2)
  let L := A.flatMap (fun t => (Duet.pairs W).map (Prod.mk t))
  let E := Duet.pairs L
  have a (x) (h : Small n x) : x ∈ L := by
    have w (u) (m : u ∈ [x.2.1,x.2.2]) : u ∈ W :=
      wordsMem (h.2 u m).1 (fun i p => List.mem_range.mpr (Nat.lt_succ_of_le ((h.2 u m).2 i p)))
    exact List.mem_flatMap.mpr ⟨_,h.1,List.mem_map.mpr
      ⟨_,Duet.pair (w x.2.1 (by simp)) (w x.2.2 (by simp)),rfl⟩⟩
  let S := words E (6*n+4)
  let P := S.flatMap fun D => E.map (Prod.mk D)
  obtain ⟨m,r⟩ := Machine.boundOn P (fun x => First n x.1 x.2)
    (fun _ _ _ g h => Nat.le_antisymm (g.2.2 _ h.2.1) (h.2.2 _ g.2.1))
  apply hasPeak (b:=m)
  · rintro t ⟨D,p,v⟩
    have y (e) (h : e ∈ p::D) : e ∈ E :=
      Duet.pair (a _ (v.1.2 e h).1) (a _ (v.1.2 e h).2)
    exact r (D,p) (List.mem_flatMap.mpr ⟨D,wordsMem v.1.1 (fun _ u =>
      y _ (List.mem_cons_of_mem _ u)),List.mem_map.mpr ⟨p,y p List.mem_cons_self,rfl⟩⟩) t v
  let u : Item := (ready,[],[])
  have z : Fits n [] (u,u) := by simp [Fits,Small,u]
  obtain ⟨b,t⟩ := minimal z (telescope (.stay (a:=u)))
  exact ⟨b,_,_,t⟩

end Identity

end
end TreeColors
