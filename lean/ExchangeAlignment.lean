import ExchangeBasics

namespace Exchanges
open Classical
noncomputable section

open Parity (Sample t0 t1 t2 t3)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4096 in
theorem allInstruments : includes Parity.instruments lenses :=
  ((((((((((((((roots.sum
    (direct Sample.u Drawer.first (fun _ _ => rfl) t0 t1)).sum
    (direct Sample.v Drawer.second (fun _ _ => rfl) t1 t2)).sum
    (direct Sample.w Drawer.third (fun _ _ => rfl) t2 t3)).sum
    (direct Sample.z Drawer.fourth (fun _ _ => rfl) t3 (Parity.tag 4))).sum
    (raisedView.{0,0} Sample.u Drawer.first (fun _ _ => rfl) t0 t1)).sum
    (raisedView.{0,1} Sample.u Drawer.first (fun _ _ => rfl) t1 t2)).sum
    (raisedView.{1,1} Sample.v Drawer.second (fun _ _ => rfl) t1 t2)).sum
    (raisedView.{0,2} Sample.u Drawer.first (fun _ _ => rfl) t2 t3)).sum
    (raisedView.{1,2} Sample.v Drawer.second (fun _ _ => rfl) t2 t3)).sum
    (raisedView.{2,2} Sample.w Drawer.third (fun _ _ => rfl) t2 t3)).sum
    (raisedView.{0,3} Sample.u Drawer.first (fun _ _ => rfl) t3 (Parity.tag 4))).sum
    (raisedView.{1,3} Sample.v Drawer.second (fun _ _ => rfl) t3 (Parity.tag 4))).sum
    (raisedView.{2,3} Sample.w Drawer.third (fun _ _ => rfl) t3 (Parity.tag 4))).sum
    (raisedView.{3,3} Sample.z Drawer.fourth (fun _ _ => rfl) t3 (Parity.tag 4)))

abbrev Layout := Parity.Port → Slot
def faithful (e : Layout) := ∀ i j, e i = e j → i = j

def showAt (e : Layout) (x : Office) : Parity.Point :=
  (fun i => send (x.slot (e i)),packet x.tray)

def valid (n : Nat) (p : Parity.Tensor) := ∀ (e : Layout), faithful e →
  ∀ x y, hue n x = hue n y → (p (showAt e x) ↔ p (showAt e y))

theorem test {f} (u : Parity.elementary f) : valid 0 f := by
  intro e _ x y h
  rcases u with ⟨i,g,t,rfl⟩|⟨i,j,rfl⟩|⟨i,j,k,rfl⟩
  · have q := atLens h (allInstruments _ t) (e i)
    exact ⟨fun v => injective ((receive _).trans ((q.mp ((receive _).symm.trans
      (congrArg post v))))),fun v => injective ((receive _).trans ((q.mpr ((receive _).symm.trans
      (congrArg post v)))))⟩
  · unfold Parity.agree showAt
    exact ⟨fun v => congrArg send ((agrees h (e i) (e j)).mp (by simpa using congrArg post v)),
      fun v => congrArg send ((agrees h (e i) (e j)).mpr (by simpa using congrArg post v))⟩
  have u := attached h (e i) (e j) (e k)
  constructor
  · intro a
    apply injective
    simpa only [Parity.joined,showAt,fused,receive] using
      u.mp (by simpa only [Parity.joined,showAt,fused,receive] using congrArg post a)
  intro a
  apply injective
  simpa only [Parity.joined,showAt,fused,receive] using
    u.mpr (by simpa only [Parity.joined,showAt,fused,receive] using congrArg post a)

end
end Exchanges
