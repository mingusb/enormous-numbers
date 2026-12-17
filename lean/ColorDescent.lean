import ColorPolynomial

namespace TreeColors
open Classical
noncomputable section
namespace PET

structure Rule (d : Nat) (P : Family → Prop) : Prop where
  base : ∀ F, small 0 F → P F
  raise : ∀ F, small d F → ∀ p, deg d p → (∀ n, P (crop F p n)) → P F

def inside (d : Nat) (T B F : Family) :=
  ∀ q ∈ F, q ∈ B ∨ ∃ r ∈ T, deg d (sub q r)
def aux (d : Nat) (P : Family → Prop) (T B : Family) :=
  ∀ F, small (d+1) F → inside d T B F → P F

def covered (d : Nat) (T F : Family) :=
  ∀ q ∈ F, deg d q ∨ ∃ r ∈ T, deg d (sub q r)

variable {d : Nat} {P : Family → Prop} {B T F : Family} {p : Poly}

theorem residue {q r} (b : deg (d+1) q) (s : deg d (sub q r)) (h) :
    deg d (sub (shift q h) r) := by
  have u := add (b h) s
  rw [show sub (shift q h) r = (fun x => diff q h x + sub q r x) by
    funext;simp only [diff,sub];omega]
  exact u

theorem retain (e : deg d p) (a : small (d+1) F)
    (b : inside d T B F) (n) :
    inside d T (crop B p n) (crop F p n) := by
  intro f g
  obtain ⟨q,w,z,h,l,rfl⟩ := member.mp g
  rcases b _ w with s|⟨r,m,u⟩
  · exact .inl (member.mpr ⟨q,s,z,h,l,rfl⟩)
  refine .inr ⟨r,m,?_⟩
  rw [show sub (sub (shift q h) p) r = sub (sub (shift q h) r) p by
    funext;simp only [sub];omega]
  exact minus (residue (a q w) u h) e

theorem strip (a : small (d+1) F) (e : small 0 B)
    (b : inside d (p::T) B F) (n) :
    covered d (T.map (fun r => sub r p)) (crop F p n) := by
  intro f g
  obtain ⟨q,w,z,h,_,rfl⟩ := member.mp g
  obtain ⟨r,m,u⟩ := (b _ w).resolve_left (fun s => z (e q s))
  have v := residue (a q w) u h
  rcases List.mem_cons.mp m with rfl|l
  · exact .inl v
  refine .inr ⟨_,List.mem_map.mpr ⟨r,l,rfl⟩,?_⟩
  rw [show sub (sub (shift q h) p) (sub r p) = sub (shift q h) r by
    funext;simp only [sub];omega]
  exact v

theorem principle (d) (P) (u : Rule d P) (F) (a : small d F) : P F := by
  induction d generalizing F P with
  | zero => exact u.base F a
  | succ d ih =>
    have cls (k) (T : Family) (len : T.length = k) (e : small (d+1) T) :
        ∀ A, small (d+1) A → covered d T A → P A := by
      induction k using Nat.strongRecOn generalizing T with
      | ind k fold =>
        have base (B : Family) (l : small 0 B) : aux d P T B := by
          intro A high r
          cases T with
          | nil =>
            exact u.base A (fun q m => l q ((r q m).resolve_right (by simp)))
          | cons p T =>
            simp only [List.length_cons] at len
            obtain ⟨v,w⟩ := List.forall_mem_cons.mp e
            apply u.raise A high p v
            intro n
            exact fold T.length (by omega) (T.map (fun r => sub r p)) (by simp) (fun q h => by
              obtain ⟨s,t,rfl⟩ := List.mem_map.mp h
              exact minus (w s t) v) _ (closed high v n) (strip high l r n)
        have recu : Rule d (aux d P T) := by
          refine ⟨base,?_⟩
          intro B b p z g A high r
          exact u.raise A high p (next z) (fun n =>
            g n _ (closed high (next z) n) (retain z high r n))
        intro A high s
        let V := A.filter (fun q => decide (deg d q))
        have v : small d V := fun _ t => of_decide_eq_true (List.mem_filter.mp t).2
        apply ih _ recu V v A high
        intro q t
        exact (s q t).imp_left (fun l => List.mem_filter.mpr ⟨t,decide_eq_true l⟩)
    apply cls F.length F rfl a F a
    intro q h
    exact .inr ⟨q,h,by rw [show sub q q = nilp by funext; simp [sub,nilp]]; exact zero d⟩

end PET

end
end TreeColors
