import ExchangePath
import OrbitVictory

/-! Comparison only. Reading attachments from right to left
makes each letter a value of the uniform binary algebra. -/

namespace Exchanges
open Classical
noncomputable section

open Parity (Key fuse symbol realize unique)
open Caucus (Dossier bond code)

def post (k : Key) := k.val Letter (fun a => plain a.1 a.2) attach

def unpack : Letter → Dossier :=
  Letter.rec (motive_1:=fun _ => Dossier) (motive_2:=fun _ => Dossier → Dossier)
    (fun n a _ f => f (code (n,a))) id (fun _ _ x h t => bond x (h t))

theorem unpacked (x y) : unpack (attach x y) = bond (unpack x) (unpack y) := by
  cases y
  rfl

theorem injective {k t} (h : post k = post t) : k = t := by
  have e (a : Key) : unpack (post a) = realize a :=
    a.property Letter Dossier (fun c => plain c.1 c.2) code attach bond unpack
      (fun _ => rfl) unpacked
  exact unique ((e k).symm.trans ((congrArg unpack h).trans (e t)))

theorem letterKey (s : Letter) : ∃ k, post k = s :=
  Letter.rec (motive_1:=fun t => ∃ k, post k = t)
    (motive_2:=fun l => ∀ n a, ∃ k, post k = Letter.send n a l)
    (fun n a _ f => f n a)
    (fun n a => ⟨symbol (n,a),rfl⟩)
    (fun x l p q n a => by
      obtain ⟨u,e⟩ := p
      obtain ⟨v,t⟩ := q n a
      exact ⟨fuse u v,show attach (post u) (post v) = _ from by rw [e,t];rfl⟩) s

def send (x : Letter) := choose (letterKey x)

@[simp] theorem receive (x : Letter) : post (send x) = x := choose_spec (letterKey x)
@[simp] theorem mutualKey (k : Key) : send (post k) = k := injective (receive _)
@[simp] theorem numeral (i) : post (Parity.natKey i) = address i := rfl
@[simp] theorem parcelKey (i) : send (address i) = Parity.natKey i := injective (receive _)
@[simp] theorem fused (i j : Key) : post (fuse i j) = attach (post i) (post j) := rfl

end
end Exchanges
