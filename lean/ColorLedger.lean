import ColorRegister

namespace TreeColors
noncomputable section
namespace Register

variable {T U : Table} {i m : Nat} {r : Row}

theorem localRule (h : Agree i T U) (a : legal T i r) : legal U i r := by
  obtain ⟨d,s,k,u⟩ := r
  cases k with
  | zero => exact a
  | succ k =>
    cases d with
    | zero =>
      obtain ⟨j,v,w,l,g⟩ := a
      exact ⟨j,v,w,(h j v).symm.trans l,g⟩
    | succ d =>
      obtain ⟨j,v,y,p,q,b,c,e,f⟩ := a
      exact ⟨j,v,y,p,q,b,(h j v).symm.trans c,(h y p).symm.trans e,f⟩

theorem copy (h : Agree m T U) (a : sound T m) : sound U m := by
  intro i l
  rw [← h i l]
  exact localRule (fun j v => h j (by omega)) (a i l)

theorem append (a : sound T m) (p : legal T m r) :
    ∃ U, sound U (m+1) ∧ Agree m T U ∧ U m = r := by
  let f := fun i => if i=m then r else T i
  have e : Agree m T f := fun i l => (ite_eq_right (Nat.ne_of_lt l)).symm
  have g : f m = r := ite_eq_left rfl
  refine ⟨f,?_,e,g⟩
  intro i l
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with b|b
  · exact copy e a i b
  subst i
  rw [g]
  exact localRule e p

theorem build (d s k) (a : sound T m) :
    ∃ U j u, m ≤ j ∧ sound U (j+1) ∧ Agree m T U ∧ U j = ⟨d,s,k,u⟩ := by
  have base (d s) {T : Table} {m} (p : sound T m) :
      ∃ U j u, m ≤ j ∧ sound U (j+1) ∧ Agree m T U ∧ U j = ⟨d,s,0,u⟩ := by
    obtain ⟨U,v,w,z⟩ := append (r:=⟨d,s,0,s⟩) p (Nat.le_refl _)
    exact ⟨U,m,s,Nat.le_refl _,v,w,z⟩
  induction d generalizing s k m T with
  | zero =>
    induction k generalizing m T with
    | zero => exact base _ _ a
    | succ k ih =>
      obtain ⟨U,j,u,r,h,b,e⟩ := ih a
      have y : legal U (j+1) ⟨0,s,k+1,u+u⟩ := ⟨j,by omega,u,e,Nat.le_refl _⟩
      obtain ⟨V,l,c,z⟩ := append h y
      exact ⟨V,j+1,_,by omega,l,fun i w => (b i w).trans (c _ (by omega)),z⟩
  | succ d ih =>
    induction k generalizing m T with
    | zero => exact base _ _ a
    | succ k loop =>
      obtain ⟨U,j,u,r,h,b,e⟩ := loop a
      obtain ⟨V,l,v,p,q,f,t⟩ := ih u (u+1) h
      have y : legal V (l+1) ⟨d+1,s,k+1,v⟩ :=
        ⟨j,by omega,l,by omega,u,v,(f j (by omega)).symm.trans e,t,Nat.le_refl _⟩
      obtain ⟨W,c,g,z⟩ := append q y
      exact ⟨W,l+1,_,by omega,c,
        fun i w => (b i w).trans ((f _ (by omega)).trans (g _ (by omega))),z⟩

theorem existsCode (n) : ∃ z, certifies n z := by
  let T : Table := fun _ => ⟨0,0,0,0⟩
  obtain ⟨U,j,u,_,h,_,e⟩ := build n n 1 (T:=T) (m:=0) (fun i l => False.elim (by omega))
  obtain ⟨z,b,v,r,w⟩ := capture U (j+1)
  exact ⟨z,b,r,j,by omega,copy (fun i p => (w i p).symm) h,u,(w _ (by omega)).trans e⟩

end Register

end
end TreeColors
