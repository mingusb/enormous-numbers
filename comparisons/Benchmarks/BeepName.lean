import BenchmarkOrder

/-!
A first-order name of the maximum last-exit time on a binary blank tape.
This file checks the syntax, symbol count, free variable, maximization
and comparison. Identification of the relation below with the operational
machine in the separate catalogue is proved in SetCoding.runCoding.
-/
namespace BeepName
open TreeNumber Descriptive Descriptive.GameComparison
open Completion.Protection.Direct.Compact.Certification (symbols rayoBits rayoBitsLeast)
open BenchmarkOrder (encode roundtrip)
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 600

def zeroF (x : V) := neg (someF fun y => mem y x)
def succF (x y : V) := allF fun v => iffF (mem v y) (alt (eqv v x) (mem v x))
def natural (x : V) := allF fun s =>
  imp (both (someF fun z => both (zeroF z) (mem z s))
    (allF fun z => imp (mem z s) (someF fun t => both (succF z t) (mem t s)))) (mem x s)
def every (s : V) (p : V → F) := allF fun x => imp (mem x s) (p x)
def existsIn (s : V) (p : V → F) := someF fun x => both (mem x s) (p x)
def uniqueIn (s : V) (p : V → F) :=
  existsIn s fun x => both (p x) (every s fun y => imp (p y) (eqv x y))
def compose (p q : V → V → F) (x y : V) :=
  someF fun u => both (p x u) (q u y)
def ten (p : V → V → F) : V → V → F :=
  let two := compose p p
  let five := compose two (compose two p)
  compose five five
def thousand := ten (ten (ten succF))
def nextPair (w : V) (p : V → V → F) := every w fun i =>
  someF fun j => both (succF i j) (p i j)
def total (n f : V) := every n fun q => uniqueIn n fun r => rel f q r

-- The two side tapes start one square from the head. A right move
-- pushes the written bit onto L and takes the new scanned bit from R.
def shift (w z c l r t u : V) (write : F) :=
  both (iffF (mem u c) (rel r t z))
   (both (iffF (rel l u z) write)
     (nextPair w fun k j => both (iffF (rel l u j) (rel l t k))
                                   (iffF (rel r u k) (rel r t j))))

def reset (w z a Q c l r u : V) :=
  both (neg (mem u a)) (both (rel Q u z) (both (neg (mem u c))
    (every w fun k => both (neg (rel l u k)) (neg (rel r u k)))))

-- h, v, d, f code halt, write-one, move-right and next-state
-- for a single value of the read bit. Extraneous members are immaterial.
def instruction (w z n a Q c l r t u q h v d f : V) :=
  both (imp (mem q h) (reset w z a Q c l r u))
    (imp (neg (mem q h)) (both (mem u a)
      (both (existsIn n fun j => both (rel f q j) (rel Q u j))
        (both (imp (mem q d) (shift w z c l r t u (mem q v)))
              (imp (neg (mem q d)) (shift w z c r l t u (mem q v)))))))

def runF (w z n a Q c l r : V) :=
  someF fun h₀ => someF fun v₀ => someF fun d₀ => someF fun f₀ =>
  someF fun h₁ => someF fun v₁ => someF fun d₁ => someF fun f₁ =>
  both (both (total n f₀) (total n f₁))
   (nextPair w fun t u =>
     both (imp (neg (mem t a)) (reset w z a Q c l r u))
       (every n fun q => imp (both (mem t a) (rel Q t q))
         (both (imp (neg (mem t c)) (instruction w z n a Q c l r t u q h₀ v₀ d₀ f₀))
               (imp (mem t c) (instruction w z n a Q c l r t u q h₁ v₁ d₁ f₁)))))

def finalExit (w n a Q x : V) :=
  existsIn n fun b => existsIn w fun t =>
    both (succF t x)
      (both (both (mem t a) (rel Q t b))
        (every w fun u => imp (mem t u) (neg (both (mem u a) (rel Q u b)))))

def lastF : SetFormula := unary fun x =>
  someF fun w => someF fun z => someF fun n =>
  someF fun a => someF fun Q => someF fun c => someF fun l => someF fun r =>
  both (allF fun k => iffF (mem k w) (natural k))
    (both (both (zeroF z) (thousand z n))
     (both (every w fun t => uniqueIn n fun q => rel Q t q)
       (both (both (mem z a) (both (rel Q z z) (both (neg (mem z c))
         (every w fun k => both (neg (rel l z k)) (neg (rel r z k))))))
         (both (runF w z n a Q c l r) (finalExit w n a Q x)))))

def lastTime (n : ℕ) := satisfiesSet lastF (fun _ => zfNumeral n)
def IsBBB1000 (n : ℕ) := lastTime n ∧ ∀ m, lastTime m → m ≤ n
def maximumF : SetFormula := .conj (.eq 0 0) (.conj natF
  (.conj lastF (.neg (.ex (.conj (.mem 1 0) (.conj natF lastF))))))
theorem count : symbols (encode maximumF) = 208900 := by decide +kernel
theorem rank : qr maximumF = 25 := by decide +kernel
theorem alone : cap maximumF = 1 := by decide +kernel
theorem oneLast : cap lastF = 1 := by decide +kernel
theorem atTime {ρ : Assignment} {n : ℕ} (h : ρ 0 = zfNumeral n) :
    satisfiesSet lastF ρ ↔ lastTime n := by
  apply agreement
  intro i hi
  rw [oneLast] at hi
  obtain rfl : i = 0 := by omega
  exact h

theorem maximumMeaning (ρ : Assignment) :
    satisfiesSet maximumF ρ ↔ ∃ n, ρ 0 = zfNumeral n ∧ IsBBB1000 n := by
  simp only [maximumF,satisfiesSet,natCheck]
  constructor
  · rintro ⟨_,⟨n,hn⟩,b,no⟩
    refine ⟨n,hn,(atTime hn).mp b,?_⟩
    intro m hm
    by_contra! lt
    exact no ⟨zfNumeral m, show ρ 0 ∈ zfNumeral m from hn.symm ▸ numeralMem n m lt,
      ⟨m,rfl⟩,(atTime (ρ:=bindSet (zfNumeral m) ρ) (n:=m) rfl).mpr hm⟩
  · rintro ⟨n,hn,b,hmax⟩
    refine ⟨True.intro,⟨n,hn⟩,(atTime hn).mpr b,?_⟩
    rintro ⟨y,hy,⟨m,hm⟩,u⟩
    have le := hmax m ((atTime hm).mp u)
    change ρ 0 ∈ y at hy
    change y = zfNumeral m at hm
    rw [hn,hm] at hy
    obtain ⟨k,lt,e⟩ := (smaller _ _).mp hy
    have := zfNumeralInjective e
    omega

theorem aboveBeep {n : ℕ} (h : IsBBB1000 n) : rayoBits > n := by
  apply rayoBitsLeast.1
  refine ⟨encode maximumF, ⟨by decide +kernel, ?_⟩, ?_⟩
  · intro i
    rw [← RayoBound.freeVars, roundtrip]
    constructor
    · intro hi
      have cap := TreeNumber.occ hi
      rw [alone] at cap
      omega
    · rintro rfl
      exact Or.inl (Or.inl rfl)
  · change Completion.Protection.Direct.Compact.Certification.setNames (encode maximumF) n
    have same (a : Assignment) : Completion.Protection.Direct.Compact.Certification.satisfiesSet (encode maximumF) a ↔
        Descriptive.satisfiesSet maximumF a := by
      rw [← RayoBound.truth, roundtrip]
    refine ⟨⟨fun _ => Descriptive.zfNumeral n, RayoBound.numeral n,
      (same _).mpr ((maximumMeaning _).mpr ⟨n,rfl,h⟩)⟩, ?_⟩
    intro a holds
    obtain ⟨m,hm,u⟩ := (maximumMeaning a).mp ((same a).mp holds)
    have eq : m = n := Nat.le_antisymm (h.2 m u.1) (u.2 n h.1)
    exact hm.trans ((congrArg Descriptive.zfNumeral eq).trans (RayoBound.numeral n))

/-- The only bridge to the sixteen entries is the first inequality.
    The assumptions refer to the respective maxima of two first-order
    predicates. Their mathematical identifications are in the paper. -/
theorem largestBenchmark {b t : ℕ} (hb : IsBBB1000 b) (ht : TreeNumber.IsTREE3 t) :
    Sixteen.A 1 > rayoBits ∧ rayoBits > b ∧ rayoBits > t :=
  ⟨RayoBound.allSixteen 1 (by decide) (by decide), aboveBeep hb,
   BenchmarkOrder.aboveTree ht⟩

#print axioms aboveBeep
#print axioms count
#print axioms rank
#print axioms largestBenchmark
end BeepName
