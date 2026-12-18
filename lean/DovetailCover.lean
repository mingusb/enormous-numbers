import DovetailClose

namespace Dovetail

theorem memPairs {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  rcases p with ⟨a,b⟩
  simp [pairs]

theorem memWords {α : Type _} {xs : List α} {w : List α} {n} :
    w ∈ words xs n ↔ w.length = n ∧ ∀ x ∈ w, x ∈ xs := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp only [words,List.mem_flatMap,List.mem_map,List.cons.injEq]
      constructor
      · rintro ⟨x,h,y,p,rfl,rfl⟩
        obtain ⟨m,q⟩ := ih.mp p
        exact ⟨congrArg Nat.succ m,by simpa using And.intro h q⟩
      · rintro ⟨m,p⟩
        exact ⟨a,p a List.mem_cons_self,w,ih.mpr ⟨Nat.succ.inj m,
          fun x h => p x (List.mem_cons_of_mem _ h)⟩,rfl,rfl⟩

theorem bitIn (b : Bool) : b ∈ bits := by cases b <;> decide

theorem memAct {q} {d : Action} : d ∈ actions q ↔ d.legal q := by
  cases d with
  | halt => simp [actions,Action.legal]
  | go b r t =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h
      obtain ⟨k,h,u⟩ := List.mem_flatMap.mp h
      obtain ⟨p,_,e⟩ := List.mem_map.mp u
      cases e
      exact List.mem_range.mp h
    · intro h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t,List.mem_range.mpr h,
        List.mem_map.mpr ⟨(b,r),memPairs.mpr ⟨bitIn b,bitIn r⟩,rfl⟩⟩)

theorem memTables {q} {m : Machine} :
    m ∈ tables q ↔ m.length = q ∧ ∀ d ∈ m, d.1.legal q ∧ d.2.legal q := by
  simp only [tables,memWords,memPairs,memAct]

theorem memBatch {p : Job} {n} : p ∈ batch n ↔ p.valid ∧ p.cost = n := by
  constructor
  · intro e
    obtain ⟨q,x,l⟩ := List.mem_flatMap.mp e
    obtain ⟨m,t,y⟩ := List.mem_flatMap.mp l
    obtain ⟨w,v,rfl⟩ := List.mem_map.mp y
    obtain ⟨r,b⟩ := memTables.mp t
    have a := (memWords.mp v).1
    have c := List.mem_range.mp x
    refine ⟨?_,?_⟩
    · unfold Job.valid
      dsimp
      rwa [r]
    · change m.length + w.length = n
      omega
  · rintro ⟨e,rfl⟩
    refine List.mem_flatMap.mpr ⟨p.code.length,List.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)),?_⟩
    exact List.mem_flatMap.mpr ⟨p.code,memTables.mpr ⟨rfl,e⟩,
      List.mem_map.mpr ⟨p.input,memWords.mpr ⟨by simp [Job.cost],fun b _ => bitIn b⟩,rfl⟩⟩

theorem memRoster {p : Job} {r} : p ∈ roster r ↔ p.valid ∧ p.cost < r := by
  induction r with
  | zero => simp [roster]
  | succ r ih =>
    rw [roster,List.mem_append,ih,memBatch,← and_or_left]
    exact and_congr_right fun _ => by omega

end Dovetail
