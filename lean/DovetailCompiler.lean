import DovetailForms
import DovetailCover

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! Verified stack effects. A fragment is valid on every initial stack.
The cost counts actual instructions, including each fetch and shift. -/

def legal (l : List Op) := ∀ o ∈ l, o ∈ alphabet

def Makes (x : Wire) (k : Nat) :=
  ∃ l : List Op, legal l ∧ l.length ≤ k ∧ ∀ s, execute l s = x :: s

def Has {I : Type w} {A : Type u} [Track.{u}] (s : I → Context) (f : I → A) (k : Nat) :=
  ∃ x, Makes x k ∧ ∀ i, x (s i) = tag (f i)

def home : Context → Context := id
abbrev Knows {A : Type u} [Track.{u}] (x : A) := Has home (fun _ => x)

def extend (s : I → Context) (A : Type u) [Track.{u}] : I × A → Context :=
  fun i => tag i.2 :: s i.1

attribute [local irreducible] alphabet pools pages
variable {I : Type w} {k n : Nat} {s : I → Context} {x y : Wire}

theorem readTag [Track.{u}] {A : Type u} {f : A → Cell} (x : A) :
    read A (tag x) f = f x := by
  have h : ∃ a : A, tag a = tag x := ⟨x,rfl⟩
  rw [read,dite_eq_left h]
  exact congrArg f (Track.inj (choose_spec h))

theorem legal.join {a b : List Op} (p : legal a) (q : legal b) : legal (a ++ b) := by
  intro o w
  exact (List.mem_append.mp w).elim (p o) (q o)

theorem legalOne {o : Op} (a : o ∈ alphabet) : legal [o] :=
  fun _ h => (List.mem_singleton.mp h).symm ▸ a

theorem execAdd (a b : List Op) (s : Stack) :
    execute (a ++ b) s = execute b (execute a s) := List.foldl_append

theorem Makes.first {o} (h : o ∈ alphabet) (e : ∀ s : Stack, o s = x :: s) :
    Makes x 1 := ⟨[o],legalOne h,Nat.le_refl _,e⟩

theorem Makes.one {o : Op} {z} (p : Makes x n) (h : o ∈ alphabet)
    (e : ∀ s : Stack, o (x :: s) = z :: s) : Makes z (n+1) := by
  obtain ⟨a,l,b,r⟩ := p
  refine ⟨a ++ [o],l.join (legalOne h),?_,fun s => ?_⟩
  · rw [List.length_append,List.length_singleton]
    exact Nat.succ_le_succ b
  · rw [execAdd,r];exact e _

theorem Makes.two {o : Op} {z} (p : Makes x n) (q : Makes y k) (h : o ∈ alphabet)
    (e : ∀ s : Stack, o (y :: x :: s) = z :: s) : Makes z (n+k+1) := by
  obtain ⟨a,l,b,r⟩ := p
  obtain ⟨d,j,c,t⟩ := q
  refine ⟨a ++ d ++ [o],(l.join j).join (legalOne h),?_,fun s => ?_⟩
  · rw [List.length_append,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (Nat.add_le_add b c)
  · rw [execAdd,execAdd,r,t];exact e _

theorem initial {o} (h : o ∈ ([id,fetch,shift] : List Op)) : o ∈ alphabet := by
  simp only [alphabet,operations,dictionary,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl h)))))))))

theorem Has.budget {A : Type u} [Track.{u}] {f : I → A} (a : Has s f n) (l : n ≤ k) :
    Has s f k := by
  obtain ⟨x,⟨p,e,h,w⟩,b⟩ := a
  exact ⟨x,⟨p,e,Nat.le_trans h l,w⟩,b⟩

theorem Has.same {A : Type u} [Track.{u}] {f g : I → A} (a : Has s f n)
    (e : ∀ i, f i = g i) : Has s g n := (funext e) ▸ a

theorem Has.pull {A : Type u} [Track.{u}] {f : I → A} (a : Has s f n)
    (B : Type v) [Track.{v}] :
    Has.{u,_} (extend s B) (fun i => f i.1) (n+1) := by
  obtain ⟨x,p,w⟩ := a
  exact ⟨fun e => x e.tail,p.one (initial (o:=shift) (by simp)) (fun _ => rfl),fun i => w i.1⟩

theorem variableHere (s : I → Context) (A : Type u) [Track.{u}] :
    Has (extend s A) (fun i => i.2) 1 :=
  ⟨fun e => e.headD .dead,Makes.first (initial (o:=fetch) (by simp)) (fun _ => rfl),fun _ => rfl⟩

theorem atom {A : Type u} [Track.{u}] {a : A} (p : post a ∈ alphabet) :
    Knows a 1 :=
  ⟨fun _ => tag a,Makes.first p (fun _ => rfl),fun _ => rfl⟩

theorem Knows.any {A : Type u} [Track.{u}] {a : A} (p : Knows a n)
    (s : I → Context) : Has s (fun _ => a) n := by
  obtain ⟨x,h,b⟩ := p
  exact ⟨x,h,fun i => b (s i)⟩

end
end Dovetail.Code
