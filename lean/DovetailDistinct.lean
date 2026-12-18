import DovetailFinal

namespace Dovetail

private theorem maps {α β : Type} {l : List α} {f : α → β} (n : l.Nodup)
    (h : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (n.imp fun e p => e (h _ _ p))

private theorem chunks {α β : Type} {l : List α} {f : α → List β} (n : l.Nodup)
    (d : ∀ i, (f i).Nodup)
    (sep : ∀ i j x, x ∈ f i → x ∈ f j → i = j) : (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    obtain ⟨w,u⟩ := List.nodup_cons.mp n
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨d a,ih u,?_⟩
    rintro x hx y hy rfl
    obtain ⟨b,h,l⟩ := List.mem_flatMap.mp hy
    exact w ((sep a b _ hx l).symm ▸ h)

private theorem uniquePairs {α β : Type} {l : List α} {r : List β} (a : l.Nodup)
    (b : r.Nodup) : (pairs l r).Nodup := by
  apply chunks a (fun x => maps b (by simp))
  intro i j x u v
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
  obtain ⟨_,_,w⟩ := List.mem_map.mp v
  exact (Prod.mk.inj w).1.symm

private theorem uniqueWords {α : Type} {l : List α} (a : l.Nodup) (n) :
    (words l n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply chunks a (fun _ => maps ih (by simp))
    intro i j x u v
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,w⟩ := List.mem_map.mp v
    exact (List.cons.inj w).1.symm

private theorem bitUnique : bits.Nodup := by decide

theorem actionsUnique (q) : (actions q).Nodup := by
  rw [actions,List.nodup_cons]
  refine ⟨by simp,?_⟩
  apply chunks List.nodup_range (fun t => maps (uniquePairs bitUnique bitUnique) ?_)
  · intro i j x u v
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,w⟩ := List.mem_map.mp v
    exact (Action.go.inj w).2.2.symm
  · rintro ⟨x,y⟩ ⟨u,v⟩ w
    cases w
    rfl

theorem batchUnique (n) : (batch n).Nodup := by
  unfold batch
  apply chunks List.nodup_range
  · intro q
    unfold tables
    apply chunks (uniqueWords (uniquePairs (actionsUnique q) (actionsUnique q)) q)
    · exact fun _ => maps (uniqueWords bitUnique _) (by simp)
    · intro i j p x y
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
      obtain ⟨_,_,w⟩ := List.mem_map.mp y
      exact (Job.mk.inj w).1.symm
  · intro i j p x y
    obtain ⟨m,h,v⟩ := List.mem_flatMap.mp x
    obtain ⟨m',h',v'⟩ := List.mem_flatMap.mp y
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    obtain ⟨_,_,w⟩ := List.mem_map.mp v'
    exact (memTables.mp h).1.symm.trans ((congrArg List.length
      (Job.mk.inj w).1.symm).trans (memTables.mp h').1)

theorem unique (r) : (roster r).Nodup := by
  induction r with
  | zero => exact List.nodup_nil
  | succ r ih =>
    rw [roster,List.nodup_append]
    refine ⟨ih,batchUnique r,?_⟩
    rintro a u b v rfl
    exact Nat.ne_of_lt (memRoster.mp u).2 (memBatch.mp v).2

end Dovetail
