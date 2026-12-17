import ColorJoint

namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk Blueprints Exchange

def agenda (X : Engine) (T : Rule) : Library :=
  fun U f p => planned f X p T U f
def mobilize (X : Engine) : Engine := fun T => react (agenda X T) (X T)
def fuel (Y : Gauge) : Gauge := fun P => useScale (Y P)

theorem mobile : Builds mobilize fuel := by
  constructor
  · intro X Y e
    constructor
    · intro T P t
      exact retain (e.preserves t) _
    · intro T P t U u f n h z p v l a
      exact Nat.lt_trans (e.outruns t u f h z l a)
        (Outruns.more (overSingle (e.preserves t) _) u f h z)
    intro T P t B b x h d
    exact Nat.lt_trans (e.taller t b h d)
      (sweepHigher (Taller.preserve (e.preserves t).advances b) h d)
  · intro X Y T P e t
    exact overSingle (e.preserves t) _
  intro X Y T P e t B b x h d
  exact sweepHigher (Taller.preserve (e.preserves t).advances b) h d

def engine86 := mobilize engine85
def gauge86 := fuel gauge85
def control86 := engine86 control85
def meter86 := gauge86 meter85

theorem imp86 : Improves engine86 gauge86 := mobile.gives imp85
theorem sound86 : Sound control86 meter86 := imp86.preserves sound85
theorem faster86 : Outruns control86 control85 := imp86.outruns sound85
theorem taller86 : Taller meter86 meter85 := imp86.taller sound85

def directory := calls (agenda engine85 control85)

theorem address86 {f p t} (w : Writes f p [] t) (U x) :
    directory U f (address p x) = t.act engine85 control85 U f x := by
  unfold directory calls
  rw [lookup]
  unfold agenda planned
  rw [reads w]

theorem switches86 {U} (w : Lift U) (f) :
    Escapes (control86 U f) (directory U f) :=
  joint (imp85.preserves sound85) w _ _

end Levels

end
end TreeColors
