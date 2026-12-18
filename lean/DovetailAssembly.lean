import DovetailPayment

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/- Each application consumes exactly one instruction after the arguments.
The two digits on an assembly rule specify input and output universes. -/
attribute [local irreducible] alphabet pools pages

theorem app00 {I : Type w} {s : I → Context} {A : Type 0} {B : Type 0}
    {f : I → A → B} {x : I → A} {m n} (g : Has.{0,_} s f n)
    (h : Has.{0,_} s x m) [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{0,_} s (fun i => f i (x i)) (n+m+1) :=
  Has.call.{0,0} g h (fits A d) (fits B e)

theorem lam00 {I : Type w} {s : I → Context} {A : Type 0} {B : Type 0}
    {g : I × A → B} {n} (h : Has.{0,_} (extend s A) g n)
    [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{0,_} s (fun i x => g (i,x)) (n+1) :=
  Has.lam.{0,0} (f:=fun i x => g (i,x)) h (fits A d) (fits B e)

theorem app09 {I : Type w} {s : I → Context} {A : Type 0} {B : Type 9}
    {f : I → A → B} {x : I → A} {m n} (g : Has.{9,_} s f n)
    (h : Has.{0,_} s x m) [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i => f i (x i)) (n+m+1) :=
  Has.call.{0,9} g h (fits A d) (fits B e)

theorem lam09 {I : Type w} {s : I → Context} {A : Type 0} {B : Type 9}
    {g : I × A → B} {n} (h : Has.{9,_} (extend s A) g n)
    [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i x => g (i,x)) (n+1) :=
  Has.lam.{0,9} (f:=fun i x => g (i,x)) h (fits A d) (fits B e)

theorem app90 {I : Type w} {s : I → Context} {A : Type 9} {B : Type 0}
    {f : I → A → B} {x : I → A} {m n} (g : Has.{9,_} s f n)
    (h : Has.{9,_} s x m) [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{0,_} s (fun i => f i (x i)) (n+m+1) :=
  Has.call.{9,0} g h (fits A d) (fits B e)

theorem lam90 {I : Type w} {s : I → Context} {A : Type 9} {B : Type 0}
    {g : I × A → B} {n} (h : Has.{0,_} (extend s A) g n)
    [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i x => g (i,x)) (n+1) :=
  Has.lam.{9,0} (f:=fun i x => g (i,x)) h (fits A d) (fits B e)

theorem app99 {I : Type w} {s : I → Context} {A : Type 9} {B : Type 9}
    {f : I → A → B} {x : I → A} {m n} (g : Has.{9,_} s f n)
    (h : Has.{9,_} s x m) [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i => f i (x i)) (n+m+1) :=
  Has.call.{9,9} g h (fits A d) (fits B e)

theorem lam99 {I : Type w} {s : I → Context} {A : Type 9} {B : Type 9}
    {g : I × A → B} {n} (h : Has.{9,_} (extend s A) g n)
    [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i x => g (i,x)) (n+1) :=
  Has.lam.{9,9} (f:=fun i x => g (i,x)) h (fits A d) (fits B e)

theorem arith {o : Op} (h : o ∈ arithmetic) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inl (.inl (.inr h)))

theorem ported {o : Op} (h : o ∈ ports) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inl (.inr h))

theorem stored {o : Op} (h : o ∈ containers) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inr h)

theorem device {o : Op} (h : o ∈ devices) : o ∈ alphabet :=
  by rw [alphabet,operations]; exact List.mem_append_right _ h

theorem castKey {A : Index} (h : A ∈ keys) : Knows.{9} A 1 := by
  apply atom
  apply device
  simp only [devices,List.mem_append]
  exact .inl (.inl (.inl (.inl (List.mem_map_of_mem h))))

theorem castNum {x : Message} (h : x ∈ numerals) : Knows.{9} x 1 := by
  apply atom
  apply device
  simp only [devices,List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_map_of_mem h))))

theorem castSmall {x} (h : x ∈ samples) : Knows.{9} (Fusion.Dot.point (port1.send x)) 1 := by
  apply atom
  apply device
  simp only [devices,List.mem_append]
  exact .inl (.inl (.inr (List.mem_map_of_mem (List.mem_map_of_mem h))))

theorem castType {x} (h : x ∈ spaces) : Knows.{9} (Fusion.Dot.point (port2.send x)) 1 := by
  apply atom
  apply device
  simp only [devices,List.mem_append]
  exact .inl (.inr (List.mem_map_of_mem (List.mem_map_of_mem h)))

theorem castBand {x} {l} (e : x ∈ l) (h : l ∈ bands) : Knows.{9} x 1 :=
  atom (device (List.mem_append_right _
    (List.mem_map_of_mem (List.mem_flatten.mpr ⟨l,h,e⟩))))

end
end Dovetail.Code
