def join (p q : Plot X) : Plot X := fun x y => ∃ z, p x z ∧ q z y
def links (A : Art X) : Art X := fun r =>
  A r ∨ ∃ p q, A p ∧ A q ∧ r = join p q
def art (L : List (Plot X)) : Nat → Art X
  | 0 => mask (fun p => p ∈ L)
  | k+1 => mask (links (art L k))
def project (h : Nat → X) (p : Plot X) : Board := fun c => p (h c.1) (h c.2)
def possible (L : List (Plot X)) (h : Nat → X) (k n : Nat) :=
  ∃ r f, art L k r ∧ diagram (project h r) ∧ play (project h r) f n

def depth := arrangements (2^25)
def score := record backgrounds solid depth

noncomputable def hundredThirdEntry := Galleries.score
