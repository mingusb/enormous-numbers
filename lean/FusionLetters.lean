import FusionNetworks

namespace Fusion.Bridge
open Classical Canopy
noncomputable section

/-! A message is a natural family over all algebras with constants
and a binary product. Its value in the free algebra determines its
value in every algebra, including the free algebra itself. -/

inductive Word where
  | letter (m : Mark)
  | join (a b : Word)

def alphabet : Algebra := ⟨Word,Word.letter,Word.join⟩

def read (a : Algebra) : Word → a.space
  | .letter x => a.input x
  | .join u v => a.mix (read a u) (read a v)

def phrase : Word → Message
  | .letter x => send x
  | .join x y => tie (phrase x) (phrase y)

theorem interprets (a : Algebra) (w : Word) : (phrase w).val a = read a w := by
  induction w with
  | letter => rfl
  | join x y h k => exact congr (congrArg a.mix h) k

theorem captures (w : Word) : (phrase w).val alphabet = w := by
  induction w with
  | letter => rfl
  | join x y h k => exact congr (congrArg Word.join h) k

theorem determined (m : Message) : phrase (m.val alphabet) = m := by
  refine Subtype.ext (funext fun a => (interprets a _).trans ?_)
  exact m.property alphabet a (read a) (fun _ => rfl) (fun _ _ => rfl)

abbrev Ink := Shape (Bin Mark) (Bin Empty) (Bin Unit) (Bin Empty)

def encode : Word → Ink
  | .letter m => .atom (put m)
  | .join s t => .bridge (put ()) (encode s) (encode t)

def decode : Ink → Word :=
  Shape.rec (motive := fun _ => Word)
    (fun x => .letter (get Mark x)) (fun a _ _ => (get Empty a).elim)
    (fun _ _ _ => Word.join) (fun a _ _ => (get Empty a).elim)

theorem correctWord (w) : decode (encode w) = w := by
  induction w with
  | letter m => exact congrArg Word.letter (put_back m)
  | join _ _ i j => exact congr (congrArg Word.join i) j

theorem correctInk (t) : encode (decode t) = t := by
  induction t with
  | atom x => exact congrArg Shape.atom (put_forth x)
  | pendant a => exact (get Empty a).elim
  | spray a => exact (get Empty a).elim
  | bridge x a b i j =>
    cases x
    change encode (Word.join (decode a) (decode b)) = _
    rw [encode,i,j]
    rfl

instance (priority := high) : Vessel Message where
  carrier := Ink
  put m := encode (m.val alphabet)
  get t := phrase (decode t)
  back m := (congrArg phrase (correctWord _)).trans (determined m)
  forth t := (congrArg encode (captures _)).trans (correctInk t)

theorem letters (a : Domain Mark 2) : Presented (labels Mark Empty Unit Empty) 4 :=
  a.four Domain.nil Domain.unit Domain.nil

theorem msgType (a : Domain Mark 2) : Domain Message 5 :=
  (letters a).domain in2_6 rfl

theorem mail (a : Domain Mark 2) : Source send 5 := by
  refine (letters a).extract in2_7 ?_
  apply congrArg (@Dot.point (Bin Mark → Ink))
  funext m
  change Shape.atom m = encode (.letter (get Mark m))
  rw [encode,put_forth]

theorem combineMessages (a : Domain Mark 2) : Source tie 10 := by
  have l : Source (fun _ : Unit => tie) 5 := by
    refine (letters a).extract in2_9 ?_
    apply congrArg (@Dot.point (Bin Unit → Ink → Ink → Ink))
    funext x p q
    cases x
    have h (t : Ink) : encode ((phrase (decode t)).val alphabet) = t :=
      (congrArg encode (captures (decode t))).trans (correctInk t)
    have j := congr (congrArg (Shape.bridge (put ())) (h p).symm) (h q).symm
    exact j
  have t := msgType a
  exact (l.ap (supplied in2_2) (t.fn (t.fn t))).weaken (by decide)

end
end Fusion.Bridge
