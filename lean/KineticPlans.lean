import KineticSensors

/-! Nested plans can be compared over a single carrier. A tree has a
reading at every depth, and every plan has a tree with that reading. -/
namespace TreeColors.FlatPlan
open Classical Garden Garden.Plant Plans
noncomputable section

def number : Plant → Nat
  | root n _ => n
def children : Plant → List Plant
  | root _ l => l
def entries (x : Plant) := (children x).map (fun p =>
  (decide (number p = 1), (children p).getD 0 (root 0 [])))

def read : (d : Nat) → Plant → Plan d
  | 0,x => number x
  | d+1,x => (entries x).map fun p => (p.1,read d p.2)
def write : (d : Nat) → Plan d → Plant
  | 0,n => root n []
  | d+1,l => root 0 (l.map fun p => root p.1.toNat [write d p.2])

theorem roundTrip (d : Nat) (p : Plan d) : read d (write d p) = p := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [write,read,entries,children,List.map_map]
    change List (Bool × Plan d) at p
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left ?_) (List.map_id p)
    intro a _
    rcases a with ⟨b,q⟩
    change (decide (b.toNat = 1), read d (write d q)) = (b,q)
    rw [ih]
    cases b <;> rfl

def ok : Nat → Nat → Plant → Prop
  | 0,t,x => number x ≤ t
  | d+1,t,x => entries x ≠ [] ∧ (entries x).length ≤ t ∧ ∀ a ∈ entries x, ok d t a.2

def related : Nat → Bool → Plant → Plant → Prop
  | 0,_,x,y => number x ≤ number y
  | d+1,b,x,y => answer b (Plans.tag (related d (!b))) (entries x) (entries y)

theorem checked (d t x) : ok d t x ↔ allowed d t (read d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [ok,read,allowed]
    simp only [ne_eq,List.map_eq_nil_iff,List.length_map,List.forall_mem_map,ih]

theorem stepMap {A B : Type} (g : A → B) (l : List A) (p : B → Prop) :
    (∃ x ∈ l.map g, p x) ↔ ∃ y ∈ l, p (g y) := by
  constructor
  · rintro ⟨x,w,h⟩
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp w
    exact ⟨y,k,h⟩
  rintro ⟨y,k,h⟩
  exact ⟨_,List.mem_map.mpr ⟨y,k,rfl⟩,h⟩

theorem compare (d b x y) :
    related d b x y ↔ matchesAt d b (read d x) (read d y) := by
  induction d generalizing b x y with
  | zero => rfl
  | succ d ih =>
    rw [related,read,read,matchesAt]
    cases b <;> simp only [answer,Bool.false_eq_true,ite_true,ite_false,List.forall_mem_map,stepMap,Plans.tag,ih]

def score (n) := record (related (n+1) true) (fun i => ok (n+1) (n+i))

theorem equalRun : score = Plans.run := by
  funext n
  unfold score Plans.run record
  apply congrArg peak
  funext k
  apply propext
  constructor
  · rintro ⟨x,h,a⟩
    exact ⟨fun i => read (n+1) (x i),fun i s => (checked ..).mp (h i s),
      fun i j u v w => a i j u v ((compare ..).mpr w)⟩
  rintro ⟨x,h,a⟩
  refine ⟨fun i => write (n+1) (x i),fun i s => (checked ..).mpr ?_,
    fun i j u v w => a i j u v ?_⟩
  · rw [roundTrip];exact h i s
  simpa only [roundTrip] using (compare ..).mp w

end
end TreeColors.FlatPlan
