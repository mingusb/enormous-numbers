import KineticEnergy

namespace Kinetic
noncomputable section

universe u v
def Trace {ι : Sort u} (e x : ι → Signal) (n : Nat) :=
  ∃ f ∈ row n, ∀ i, f (e i) = x i

def Tells {ι : Sort u} (e : ι → Signal) (p : ι → Prop) (n : Nat) :=
  Trace e (fun i => flag (p i)) n

variable {ι : Sort u} {e x y z : ι → Signal} {n m : Nat}

theorem Trace.grow (h : Trace e x n) (w : n ≤ m) : Trace e x m := by
  obtain ⟨f,h,b⟩ := h
  exact ⟨f,survives w h,b⟩

theorem Trace.eq (h : Trace e x n) (a : ∀ i, x i = y i) : Trace e y n := by
  rw [← funext a]
  exact h

theorem Trace.pull {ι' : Sort v} (h : Trace e x n) (u : ι' → ι) :
    Trace (fun j => e (u j)) (fun j => x (u j)) n := by
  obtain ⟨f,h,b⟩ := h
  exact ⟨f,h,fun j => b _⟩

theorem Trace.source (e : ι → Signal) : Trace e e 0 := ⟨id, List.mem_cons_self, fun _ => rfl⟩

theorem joinWire {a b : Channel} {H : Channel → Channel → Channel}
    (z : H ∈ binary) (f : a ∈ row n) (g : b ∈ row m) :
    H a b ∈ row (n+m+1) := by
  rw [row,spawn]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,z,List.mem_flatMap.mpr
    ⟨a,survives (Nat.le_add_right _ _) f,List.mem_map.mpr ⟨b,?_,rfl⟩⟩⟩)
  exact survives (Nat.le_add_left _ _) g

theorem liftWire {a : Channel} {H : Channel → Channel} (z : H ∈ unary)
    (f : a ∈ row n) : H a ∈ row (n+1) := by
  rw [row,spawn]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,z,List.mem_map.mpr ⟨_,f,rfl⟩⟩))

theorem Trace.after (h : Trace e x n) (g : Trace x y m) : Trace e y (m+n+1) := by
  obtain ⟨a,r,p⟩ := h
  obtain ⟨b,s,q⟩ := g
  refine ⟨_,joinWire (H:=through) (by simp [binary]) s r,fun i => ?_⟩
  rw [through,p,q]

theorem Trace.orig {f} (a : f ∈ starts) (e : ι → Signal) :
    Trace e (fun i => f (e i)) 0 := ⟨f,a,fun _ => rfl⟩

theorem Trace.zero (e : ι → Signal) : Trace e (fun _ => digit 0) 0 :=
  Trace.orig (f:=fun _ => digit 0) (by simp [starts]) e

theorem Trace.one (e : ι → Signal) : Trace e (fun _ => digit 1) 1 :=
  ((Trace.zero e).after (Trace.orig (f:=step) (by simp [starts]) _)).eq
    (fun _ => by rw [step,valueDigit])

theorem Trace.l (h : Trace e x n) : Trace e (fun i => left (x i)) (n+1) :=
  (h.after (Trace.orig (f:=left) (by simp [starts]) _)).grow (by omega)

theorem Trace.r (h : Trace e x n) : Trace e (fun i => right (x i)) (n+1) :=
  (h.after (Trace.orig (f:=right) (by simp [starts]) _)).grow (by omega)

theorem Trace.prev {a : ι → Signal} (h : Trace e x n) :
    Trace (fun i => pair (e i) (a i)) x (n+2) :=
  ((Trace.source _).l.eq (fun i => leftPair (e i) (a i))).after h

theorem Trace.top {a : ι → Signal} :
    Trace (fun i => pair (e i) (a i)) a 1 :=
  (Trace.source _).r.eq (fun i => rightPair (e i) (a i))

theorem Trace.pair (a : Trace e x n) (b : Trace e y m) :
    Trace e (fun i => Kinetic.pair (x i) (y i)) (n+m+1) := by
  obtain ⟨f,d,u⟩ := a
  obtain ⟨g,w,v⟩ := b
  exact ⟨_,joinWire (H:=contact) (by simp [binary]) d w,fun i => by rw [contact,u,v]⟩

theorem Trace.observe (a : Trace e x n) (b : Trace e y m) :
    Trace e (fun i => look (x i) (y i)) (n+m+1) := by
  obtain ⟨f,d,u⟩ := a
  obtain ⟨g,w,v⟩ := b
  exact ⟨_,joinWire (H:=decodeAt) (by simp [binary]) d w,fun i => by rw [decodeAt,u,v]⟩

theorem Trace.measure (a : Trace e x n) (b : Trace e y m) :
    Tells e (fun i => x i = y i) (n+m+1) := by
  obtain ⟨f,d,u⟩ := a
  obtain ⟨g,w,v⟩ := b
  exact ⟨_,joinWire (H:=compareAt) (by simp [binary]) d w,fun i => by rw [compareAt,u,v]⟩

theorem Trace.inside (a : Trace e x n) (b : Trace e y m) :
    Tells e (fun i => has (x i) (y i)) (n+m+1) := by
  obtain ⟨f,d,u⟩ := a
  obtain ⟨g,w,v⟩ := b
  exact ⟨_,joinWire (H:=Kinetic.inside) (by simp [binary]) d w,fun i => by rw [Kinetic.inside,u,v]⟩

theorem Trace.only (a : Trace e x n) : Trace e (fun i => takeOne (has (x i))) (n+1) := by
  obtain ⟨f,d,u⟩ := a
  exact ⟨_,liftWire (H:=isolate) (by simp [unary]) d,fun i => by rw [isolate,u]⟩

theorem Trace.lamp {k} (a : Trace (fun _ : Unit => digit 0) (fun _ => digit k) n) :
    2^k < heat n := by
  obtain ⟨f,d,u⟩ := a
  have r := weight d
  unfold active lamps at r
  rw [u (),valueDigit] at r
  exact r

end
end Kinetic
