import LocksExtend

namespace Locks
open Classical
noncomputable section

open Rooks (Size)
open Distances (Sample Row origin)
universe u v
variable {I : Type u} {e : I → Object} {s : Size.{v}}

theorem link00 : crossed.{0,0} Rooks.small Rooks.small := by
  intro r h
  change r ∈ shift.{0,0} ground (fun A => first (put A)) ground (fun A => first (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem neutralCode (d : Zone s) (l : crossed.{0,v} Rooks.small s) (e : I → Object) :
    computes e (fun _ => sheet s Distances.neutral) 12 := by
  have z : computes e (fun _ => data Rooks.small (put 0)) 0 :=
    pure (show fixed (natural 0) ∈ base by simp [base]) e
  have y := applyArc zone0.points (l:=fun v' => key (s.dot (ULift.up.{v} v'.2)))
    (l (by simp [shift,Rooks.Size.dot])) z
  have t := d.kindOf y
  have q : computes e (fun _ => data s (put (fun _ : ULift.{v} Nat => ULift.up.{v} 0))) 2 :=
    applyArc d.points (l:=fun x => data s (put (fun _ : x.1 => x.2)))
      (d.ops (by simp [rules,data])) y
  exact ((t.join t).join ((y.join y).join (q.join (d.nil t)))).raise (by decide)

theorem originCode {a : I → Nat} {n} (h : computes e (fun i => natural (a i)) n) :
    computes e (fun i => row (origin (a i))) (n+21) := by
  have r := (neutralCode zone0 link00 e).join (neutralCode zone1 link01 e)
  have t := (neutralCode zone2 link02 e).join (neutralCode zone3 link03 e)
  exact (h.join (r.join t)).raise (by omega)

def observation := 240 + 200 * Distances.layers

theorem appearance {I : Type 5} {e : I → Object} {a b : I → Nat} {n}
    (h : computes e (fun i => natural (a i)) n) (g : computes e (fun i => natural (b i)) n) :
    answers e (fun i => Distances.pattern (a i) (b i)) (n+observation) := by
  have u : access e 1 (fun i _ => origin (a i)) (n+21) := fun _ _ => originCode h
  have v : access e 1 (fun i _ => origin (b i)) (n+21) := fun _ _ => originCode g
  exact (everyLayer Distances.layers u v).raise (by unfold observation depth; omega)

end
end Locks
