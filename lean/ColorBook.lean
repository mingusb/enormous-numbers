import ColorEquation

namespace TreeColors
noncomputable section
namespace Identity
open Tag Rewrite

def basics : Book :=
  [((work 0,[],[]),(ready,[],[0])),
   ((ready,[0],[]),(sweep,[],[])),
   ((sweep,[],[0]),(sweep,[],[])),
   ((sweep,[],[1]),(halt,[],[]))]

def stage (k : Nat) : Book :=
  [((work (k+1),[],[0]),(work (k+1),[k+1],[])),
   ((work (k+1),[],[1]),(work k,[],[0,1])),
   ((ready,[k+1],[]),(work k,[],[]))]

def program (n) := basics ++ (List.range (2*n)).flatMap stage

def advance : Item → Option Item
  | (work 0,a,b) => some (ready,a,0::b)
  | (work (k+1),a,0::b) => some (work (k+1),(k+1)::a,b)
  | (work (k+1),a,1::b) => some (work k,a,0::1::b)
  | (ready,0::a,b) => some (sweep,a,b)
  | (ready,(k+1)::a,b) => some (work k,a,b)
  | (sweep,a,0::b) => some (sweep,a,b)
  | (sweep,a,1::b) => some (halt,a,b)
  | _ => none

theorem sim {n s t} (h : Apply (program n) s t) : advance s = some t := by
  obtain ⟨e,l,a,b,rfl,rfl⟩ := h
  rcases List.mem_append.mp l with z|z
  · simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨k,_,p⟩ := List.mem_flatMap.mp z
  simp only [stage,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl <;> rfl

theorem deterministic (n) : Deterministic (Apply (program n)) :=
  fun a b => Option.some.inj ((sim a).symm.trans (sim b))

def final : Item := (halt,[],[])

theorem finished (n) : Terminal (Apply (program n)) final := by
  intro t h
  have : none = some t := sim h
  contradiction

def data (j) := List.replicate j 0 ++ [1]
def start (n : Nat) : Item := (work (2*n),[0],data n)
def Full (n) := (start n,final)

theorem basicOK (n) : ∀ e ∈ basics, Small n e.1 ∧ Small n e.2 := by
  intro e l
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl|rfl <;> simp [Small] <;> omega

theorem stageOK {n k} (h : k < 2*n) : ∀ e ∈ stage k, Small n e.1 ∧ Small n e.2 := by
  intro e l
  simp only [stage,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl <;> simp [Small] <;> omega

theorem budget (n) : Fits n (program n) (Full n) := by
  constructor
  · have z (l : List Nat) : (l.flatMap stage).length = 3*l.length := by
      induction l with
      | nil => rfl
      | cons k l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
                       simp [stage,Nat.mul_succ,Nat.add_comm]
    rw [program,List.length_append,z,List.length_range]
    simp [basics];omega
  intro e l
  rcases List.mem_cons.mp l with rfl|p
  · simp [Small,Full,start,final,data]
    all_goals try omega
  rcases List.mem_append.mp p with a|a
  · exact basicOK _ _ a
  obtain ⟨k,r,t⟩ := List.mem_flatMap.mp a
  exact stageOK (List.mem_range.mp r) _ t

end Identity

end
end TreeColors
