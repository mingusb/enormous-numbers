import ExchangeArcs

/-! Pick a busiest address. Its neighbours have no internal wires.
Every wire must therefore touch the complementary set. -/

namespace Exchanges
open Classical
noncomputable section

def quarter (n : Nat) := n*n/4

theorem square (a b : Nat) : a*b ≤ quarter (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (a + (a + d)) * (a + (a + d)) = a*(a+d)*4 + d*d by grind]
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show (b+d+b)*(b+d+b) = (b+d)*b*4 + d*d by grind]
  omega

theorem middle (n : Nat) : quarter n = n/2 * (n-n/2) := by
  unfold quarter
  have step (a d : Nat) (h : d ≤ 1) (u : n = a+a+d) : n*n/4 = n/2*(n-n/2) := by
    rw [show n/2 = a by omega,show n-a = a+d by omega]
    rw [show n*n = a*(a+d)*4+d*d by rw [u];grind]
    have t : d*d ≤ 1 := Nat.mul_le_mul h h
    omega
  exact step (n/2) (n%2) (by omega) (by omega)

theorem peak (l : List Nat) (f : Nat → Nat) (b : l ≠ []) :
    ∃ i ∈ l, ∀ j ∈ l, f j ≤ f i := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases e : l = []
    · subst l;exact ⟨i,by simp,by simp⟩
    obtain ⟨j,t,u⟩ := ih e
    rcases Nat.le_total (f i) (f j) with k|k
    · exact ⟨j,List.mem_cons_of_mem _ t,by
        intro x p
        rcases List.mem_cons.mp p with rfl|a
        · exact k
        exact u _ a⟩
    exact ⟨i,List.mem_cons_self,by
      intro x p
      rcases List.mem_cons.mp p with rfl|a
      · exact Nat.le_refl _
      exact Nat.le_trans (u x a) k⟩

theorem mantel {r : Net} (g : legal r) (l : List Nat) : wires r l ≤ quarter l.length := by
  by_cases b : l = []
  · subst l;simp [wires,arcs]
  obtain ⟨i,_,e⟩ := peak l (fun a => (l.filter (r a)).length) b
  let u := l.filter (r i)
  let v := l.filter (fun j => !r i j)
  have empty : arcs r u u = 0 := vacant fun j x k y =>
    g.2.2 i j k (List.mem_filter.mp x).2 (List.mem_filter.mp y).2
  have count : arcs r v l ≤ v.length * u.length := ceiling r fun j y =>
    e j (List.mem_filter.mp y).1
  have f : arcs r u l = arcs r v u := by
    rw [reverse g,splitBy _ _ _ (r i)]
    exact (congrArg (· + arcs r v u) empty).trans (Nat.zero_add _)
  have a : arcs r v l = arcs r v u + arcs r v v := by
    rw [reverse g,splitBy _ _ _ (r i)]
    exact congrArg (· + arcs r v v) (reverse g u v)
  have k : v.length * u.length ≤ quarter l.length := by
    have y : u.length + v.length = l.length := balance _ _
    exact Nat.mul_comm _ _ ▸ (y ▸ square u.length v.length)
  unfold wires
  have z : arcs r l l = arcs r u l + arcs r v l := splitBy _ _ _ (r i)
  omega

end
end Exchanges
