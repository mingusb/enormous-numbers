import FusionTrajectory

namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

def labels (A : Type u) (B : Type v) (C : Type w) (D : Type z)
    [Vessel A] [Vessel B] [Vessel C] [Vessel D] :=
  Dot.pair (.pair (name A) (name B)) (.pair (name C) (name D))

def Presented (p : Dot) (k : Nat) :=
  ∀ u v, Seen (openLab u v) (fun _ => p) k

theorem Domain.four (a : Domain A k) (b : Domain B m) (c : Domain C j) (d : Domain D n) :
    Presented (labels A B C D) (max (max k m+1) (max j n+1)+1) :=
  fun u v => ((a u v).join (b u v) in0_2).join ((c u v).join (d u v) in0_2) in0_2

theorem Presented.extract {p : Dot} (a : Presented p n) {f : Dot → Dot} (h : touch f ∈ medium)
    {x : A} (e : f p = jar x) : Source x (n+1) :=
  fun u v => ((a u v).turn h).change fun _ => e

theorem Presented.domain {p : Dot} (a : Presented p n) {f : Dot → Dot} (h : touch f ∈ medium)
    (e : f p = name A) : Domain A (n+1) :=
  fun u v => ((a u v).turn h).change fun _ => e

theorem Domain.new {Y : Type w} [Vessel Y] (a : Domain A k) (e : name A = name Y) :
    Domain Y k := fun u v => (a u v).change fun _ => e

theorem Source.relabel {x : A} {y : B} (q : Source x k) (h : jar x = jar y) :
    Source y k := fun u v => repack (q u v) fun _ => h

theorem Source.ext {x y : A} (q : Source x k) (e : x = y) : Source y k := e ▸ q

theorem Source.lambda {x : A → B} (a : Domain A n) (b : Domain B m)
    (p : ∀ u v, Hit (push (openLab u v) A) (fun i => x i.2) k) :
    Source x (max (max n m+1) k+1) := fun u v => a.lam b (p u v)

theorem Source.byValue {x : A → B} {v : A → B}
    (q : Source x k) (e : ∀ i, x i = v i) : Source v k := q.ext (funext e)

theorem Domain.cutoff {A : Type u} [Vessel A] {v : A} {b : A → Prop}
    (a : Domain A k) (q : Source b n)
    (e : ∀ x, b x ↔ x = v) : Source v (max k (max (max 1 n+1) 1+1)+1) :=
  fun u v => a.solve ((q.use _).ap (here (openLab u v) A) Domain.logic) fun _ => e

theorem transfer {X : Type w} {Y : Type z} [Vessel X] [Vessel Y]
    {f : A → B} {g : X → Y} (h : Source f k)
    (e : Bin A = Bin X) (d : Bin B = Bin Y)
    (q : ∀ a : Bin A, cast d (put (f (get A a))) = put (g (get X (cast e a)))) :
    Source g k := by
  apply h.relabel
  let F : Bin A → Bin B := put f
  let G : Bin X → Bin Y := put g
  suffices p : ∀ {S T U V : Type 8} (a : S → T) (b : U → V) (r : S = U) (t : T = V),
      (∀ x, cast t (a x) = b (cast r x)) → Dot.point a = Dot.point b from p F G e d q
  intro S T U V a b r t z
  subst U
  subst V
  exact congrArg (@Dot.point (S → T)) (funext z)

end
end Fusion
