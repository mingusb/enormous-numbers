import RooksBind

/-! A card calculation specifies every possible output, even an
ill-typed one. The stronger, open form allows later players to deal
new cards without changing the meaning of an earlier calculation. -/
namespace Rooks
open Classical
noncomputable section


variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

def access (e : Desk I) (f : Desk J) (a : J → I) :=
  ∀ ⦃t⦄, names e t → names f (fun j => t (a j))

theorem access.here (e : Desk I) : access e e id := fun _ h => h

theorem access.comb {g : Desk K} {b : K → J} (r : access e f a) (s : access f g b) :
    access e g (fun j => a (b j)) := fun _ u => s (r u)

theorem access.keep (r : access e f a) {w : J → Card} : access e (f.add w) a :=
  fun _ h => (r h).keep

theorem access.still (r : access e f a) : access e f.more (fun j => a j.1) :=
  fun _ h => (r h).still

def calcAt (e : Desk I) (x : I → Card) (n : Nat) :=
  ∀ ⦃J : Type 4⦄ ⦃f : Desk J⦄ ⦃a : J → I⦄, access e f a →
    ∀ ⦃z⦄, names f z → shows f (fun j => z j = x (a j)) n

def query (e : Desk I) (p : I → Prop) (n : Nat) :=
  ∀ ⦃J : Type 4⦄ ⦃f : Desk J⦄ ⦃a : J → I⦄, access e f a → shows f (fun j => p (a j)) n

theorem calcAt.value (r : calcAt e x n) : gives e x n :=
  r (access.here e).still e.top

theorem calcAt.pull (r : calcAt e x n) (b : access e f a) :
    calcAt f (fun j => x (a j)) n := fun _ _ _ d => r (b.comb d)

theorem calcAt.keep (r : calcAt e x n) {z} : calcAt (e.add z) x n :=
  r.pull (access.here e).keep

theorem calcAt.later (r : calcAt e x n) {m} (h : n ≤ m) : calcAt e x m :=
  fun _ _ _ b _ z => (r b z).later h

theorem query.later (r : query e p n) {m} (h : n ≤ m) : query e p m :=
  fun _ _ _ b => (r b).later h

theorem query.pull (r : query e p n) (b : access e f a) :
    query f (fun j => p (a j)) n := fun _ _ _ d => r (b.comb d)

theorem query.change (r : query e p n) (v : ∀ i, p i ↔ q i) : query e q n :=
  fun _ _ _ b => (r b).change fun _ => v _

theorem query.both (r : query e p n) (s : query e q m) :
    query e (fun i => p i ∧ q i) (max n m+2) := fun _ _ _ b => (r b).both (s b)

theorem query.either (r : query e p n) (s : query e q m) :
    query e (fun i => p i ∨ q i) (max n m+2) := fun _ _ _ b => (r b).either (s b)

theorem query.iff (r : query e p n) (s : query e q m) :
    query e (fun i => p i ↔ q i) (max n m+5) := fun _ _ _ b => (r b).iff (s b)

theorem query.flip (r : query e p n) : query e (fun i => ¬ p i) (n+1) :=
  fun _ _ _ b => (r b).flip

theorem same_mem : same ∈ checks := by
  simp only [checks,List.mem_append,pieces,List.mem_cons,true_or]

theorem names.read (r : names e x) : calcAt e x 0 :=
  fun _ _ _ h _ v => examine same_mem v (h r) v

theorem calcAt.eq (r : calcAt e x n) (s : calcAt e y m) :
    query e (fun i => x i = y i) (max n m+4) := by
  intro J f a h
  exact (r.pull h).value.bind (s h.keep (f.focus _))

theorem known {c} (h : fixedCard c ∈ checks) (e : Desk I) :
    calcAt e (fun _ => c) 0 :=
  fun _ _ _ _ _ z => examine h z z z

end
end Rooks
