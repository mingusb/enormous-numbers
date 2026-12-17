import RooksKnown
import HarmonicsNetwork

/-! Translating a connection into a game. The card table and
the game itself have no access to the earlier construction. -/
namespace Rooks
open Classical
noncomputable section


open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

def price : Jack → Nat
  | .tensor a b | .map a b => max (price a) (price b) + 12
  | .bus a => price a + 12
  | _ => 12

theorem chart {Y : I → Type 2} (r : label e large Y 0) (a : Jack) :
    label e upper (fun i => port (Y i) a) (price a) := by
  induction a with
  | unit => exact highUnit e
  | flag => exact highProp e
  | bit => exact highBool e
  | time => exact highNat e
  | free => exact label.up inLarge up23 r
  | domain => exact label.up inMiddle up13 (baseSpace0 e)
  | small => exact label.up inMiddle up13 (basePoint0 e)
  | family => exact label.up inLarge up23 (baseSpace1 e)
  | member => exact label.up inLarge up23 (basePoint1 e)
  | space => exact calcAt.later (baseSpace2 e) (by decide)
  | point => exact calcAt.later (basePoint2 e) (by decide)
  | tensor _ _ u v => exact label.prod inUpper u v
  | map _ _ u v => exact label.map inUpper u v
  | bus _ u => exact label.list inUpper u

def runs (b : Box) (n : Nat) :=
  ∀ ⦃I : Type 4⦄ (e : Desk I) (Y : I → Type 2) (x : ∀ i, port (Y i) b.src),
    label e large Y 0 → item e upper x 0 → item e upper (fun i => b.act (Y i) (x i)) n

theorem runs.atValue {b} (r : runs b n) {Y : I → Type 2} (v : ∀ i, port (Y i) b.src)
    (h : label e large Y 0) (l : item e upper v m) :
    item e upper (fun i => b.act (Y i) (v i)) (max m n + 4) := by
  intro J f a d z u
  apply (calcAt.value (item.pull l d)).bind
  let p := fun j => upper.dot (v (a j))
  exact (r (f.add p) (fun j => Y (a j)) (fun j => v (a j)) (calcAt.pull (a:=a) h d.keep)
    (f.focus p).read) (access.here _) u.keep

theorem runs.later {b} (r : runs b n) (h : n ≤ m) : runs b m := by
  intro I e Y x l v
  exact calcAt.later (r e Y x l v) h

structure works (b : Box) (n : Nat) : Prop where
  src : price b.src ≤ n
  dst : price b.dst ≤ n
  go : runs b n

theorem works.later {b} (r : works b n) (h : n ≤ m) : works b m :=
  ⟨Nat.le_trans r.src h,Nat.le_trans r.dst h,r.go.later h⟩

end
end Rooks
