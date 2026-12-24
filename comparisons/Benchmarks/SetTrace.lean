import SetSyntax
namespace SetCoding
open Descriptive Descriptive.GameComparison TreeNumber BeepName
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

structure Tape where
  a : Z
  q : Z
  c : Z
  l : Z
  r : Z
structure Col where
  h : Z
  v : Z
  d : Z
  f : Z
def Total (s f : Z) := ∀ x ∈ s, ∃ y ∈ N 1000, E f x y ∧ ∀ z ∈ N 1000, E f x z → y = z
def Blank (T : Tape) (t : ℕ) :=
  E T.q (N t) (N 0) ∧ N t ∉ T.c ∧ ∀ k : ℕ, ¬ E T.l (N t) (N k) ∧ ¬ E T.r (N t) (N k)
def Stopped (T : Tape) (t : ℕ) := N t ∉ T.a ∧ Blank T t
def Shift (c l r : Z) (t : ℕ) (v : Prop) :=
  (N (t+1) ∈ c ↔ E r (N t) (N 0)) ∧ (E l (N (t+1)) (N 0) ↔ v) ∧
  ∀ k : ℕ, (E l (N (t+1)) (N (k+1)) ↔ E l (N t) (N k)) ∧
            (E r (N (t+1)) (N k) ↔ E r (N t) (N (k+1)))
def Exec (T : Tape) (t : ℕ) (q : Z) (C : Col) :=
  (q ∈ C.h → Stopped T (t+1)) ∧
  (q ∉ C.h → N (t+1) ∈ T.a ∧
    (∃ j ∈ N 1000, E C.f q j ∧ E T.q (N (t+1)) j) ∧
    (q ∈ C.d → Shift T.c T.l T.r t (q ∈ C.v)) ∧
    (q ∉ C.d → Shift T.c T.r T.l t (q ∈ C.v)))
def Run (T : Tape) (L H : Col) :=
  (Total (N 1000) L.f ∧ Total (N 1000) H.f) ∧
  ∀ t : ℕ, (N t ∉ T.a → Stopped T (t+1)) ∧
    ∀ q ∈ N 1000, (N t ∈ T.a ∧ E T.q (N t) q) →
      (N t ∉ T.c → Exec T t q L) ∧ (N t ∈ T.c → Exec T t q H)
def Exit (T : Tape) (x : ℕ) :=
  ∃ b ∈ N 1000, ∃ t : ℕ, N x = N (t+1) ∧
    (N t ∈ T.a ∧ E T.q (N t) b) ∧
    ∀ u : ℕ, N t ∈ N u → ¬ (N u ∈ T.a ∧ E T.q (N u) b)
def Spec (x : ℕ) :=
  ∃ T : Tape, Total W T.q ∧ (N 0 ∈ T.a ∧ Blank T 0) ∧ (∃ L H : Col, Run T L H) ∧ Exit T x

theorem wEq (w : Z) : (∀ k : Z, k ∈ w ↔ k ∈ W) ↔ w = W :=
  ⟨ZFSet.ext, by rintro rfl k; rfl⟩

theorem mille {d i j : ℕ} {ρ : Assignment} (a : i ≤ d) (b : j ≤ d) :
    Sat d ρ (both (zeroF (slot i)) (thousand (slot i) (slot j))) ↔
    ρ (d-i) = N 0 ∧ ρ (d-j) = N 1000 := by
  rw [bothS,zeroS a,kiloS a b]
def lastF' (x : V) : F :=
  someF fun w => someF fun z => someF fun n =>
  someF fun a => someF fun Q => someF fun c => someF fun l => someF fun r =>
  both (allF fun k => iffF (mem k w) (natural k))
    (both (both (zeroF z) (thousand z n))
     (both (every w fun t => uniqueIn n fun q => rel Q t q)
       (both (both (mem z a) (both (rel Q z z) (both (neg (mem z c))
         (every w fun k => both (neg (rel l z k)) (neg (rel r z k))))))
         (both (runF w z n a Q c l r) (finalExit w n a Q x)))))

theorem decode (x : ℕ) : lastTime x ↔ Spec x := by
  change Sat 1 (fun _ => N x) (lastF' (slot 1)) ↔ _
  simp (disch := decide) only [lastF',runF,total,nextPair,uniqueIn,existsIn,every,instruction,
    reset,shift,finalExit,allS,negS,exS,↓ mille,bothS,impS,iffS,memS,eqS,relS,natS,succS,
    Nat.reduceAdd,Nat.reduceSub,bindSet]
  simp only [wEq,exists_eq_left,exists_and_left,forNat,exNat]
  constructor
  · rintro ⟨z,n,⟨rfl,rfl⟩,a,q,total,c,l,r,start,⟨h,v,d,f,h',v',d',f',ok⟩,exit⟩
    exact ⟨⟨a,q,c,l,r⟩,forNat.mpr total,start,⟨⟨h,v,d,f⟩,⟨h',v',d',f'⟩,ok⟩,exit⟩
  · rintro ⟨T,total,start,⟨L,H,ok⟩,exit⟩
    exact ⟨_,_,⟨rfl,rfl⟩,T.a,T.q,forNat.mp total,T.c,T.l,T.r,start,
      ⟨L.h,L.v,L.d,L.f,H.h,H.v,H.d,H.f,ok⟩,exit⟩

end
end SetCoding
