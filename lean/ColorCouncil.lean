import ColorBlueprints

/-! Compare all eligible growth methods on the same data. A finite
budget can still include presentations of infinite well-founded plans. -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk

variable {A : Type}

def elect (u : Nat → A → Prop) (n : Nat) (g : A → Nat) :=
  peak (fun v => ∃ a, u n a ∧ g a = v)

def assemble (u : Nat → A → Prop) (X : A → Engine) : Engine :=
  fun T U f n => elect u (f n+1) (fun a => amplify (X a T) U f n)

def assess (u : Nat → A → Prop) (Y : A → Gauge) : Gauge :=
  fun P B x d => elect u (span x d) (fun a => reflect (Y a P) B x d)

structure Menu (u : Nat → A → Prop) : Prop where
  includeOne : ∀ n, 0 < n → ∃ a, u n a
  extendsTo : ∀ {m n a}, m ≤ n → u m a → u n a
  bounded : ∀ n (g : A → Nat), ∃ b, ∀ a, u n a → g a ≤ b

variable {u : Nat → A → Prop} {X : A → Engine} {Y : A → Gauge}

theorem Menu.result (e : Menu u) {n} (l : 0 < n) (g : A → Nat) :
    Peak (fun v => ∃ a, u n a ∧ g a = v) (elect u n g) := by
  obtain ⟨b,p⟩ := e.bounded n g
  obtain ⟨a,h⟩ := e.includeOne n l
  apply hasPeak (b:=b) _ ⟨_,a,h,rfl⟩
  rintro v ⟨c,w,rfl⟩
  exact p c w

theorem Menu.wins (e : Menu u) {n} (l : 0 < n) (g : A → Nat) {a}
    (h : u n a) : g a ≤ elect u n g := (e.result l g).2 _ ⟨a,h,rfl⟩

theorem allEngines (e : Menu u) (r : ∀ a, Improves (X a) (Y a)) :
    Improves (assemble u X) (assess u Y) := by
  have z (a) {T P} (t : Sound T P) := faster ((r a).preserves t)
  constructor
  · intro T P t
    constructor
    · intro U B q
      constructor
      · intro f n h p v w b
        obtain ⟨a,k⟩ := e.includeOne (f n+1) (Nat.succ_pos _)
        exact Nat.lt_of_lt_of_le (((z a t).valid q).lifts f h w b)
          (e.wins (Nat.succ_pos _) (fun c => amplify (X c T) U f n) k)
      · intro x h d
        obtain ⟨a,k⟩ := e.includeOne (span x d) (Nat.succ_pos _)
        exact Nat.lt_of_lt_of_le (((z a t).valid q).grows x h d)
          (e.wins (Nat.succ_pos _) (fun c => reflect (Y c P) B x d) k)
      intro x d f h m y l
      obtain ⟨a,k,b⟩ := (e.result (n:=span x d) (Nat.succ_pos _)
        (fun c => reflect (Y c P) B x d)).1
      have j : span x d ≤ f y+1 := Nat.le_trans (limitVal h m l) (Nat.le_succ _)
      have w : reflect (Y a P) B x d = assess u Y P B x d := b
      rw [← w]
      exact Nat.lt_of_lt_of_le (((z a t).valid q).tracks h m y l)
        (e.wins (Nat.succ_pos _) (fun c => amplify (X c T) U f y) (e.extendsTo j k))
    · intro U a f n h j p v l b
      obtain ⟨c,k⟩ := e.includeOne (f n+1) (Nat.succ_pos _)
      exact Nat.lt_of_lt_of_le ((z c t).fast a f h j l b)
        (e.wins (Nat.succ_pos _) (fun i => amplify (X i T) U f n) k)
    intro B a x h d
    obtain ⟨c,k⟩ := e.includeOne (span x d) (Nat.succ_pos _)
    exact Nat.le_trans ((z c t).cover a h d)
      (e.wins (Nat.succ_pos _) (fun i => reflect (Y i P) B x d) k)
  · intro T P t U a f n h j p v l b
    obtain ⟨c,k⟩ := e.includeOne (f n+1) (Nat.succ_pos _)
    have w := (r c).preserves t
    exact Nat.lt_of_lt_of_le (Nat.lt_trans ((r c).outruns t a f h j l b)
      (Outruns.more (leap w) a f h j))
      (e.wins (Nat.succ_pos _) (fun i => amplify (X i T) U f n) k)
  intro T P t B a x h d
  obtain ⟨c,k⟩ := e.includeOne (span x d) (Nat.succ_pos _)
  have w := (r c).preserves t
  exact Nat.lt_of_lt_of_le (Nat.lt_trans ((r c).taller t a h d)
    (leapMeter (Sound.advances w) a h d))
    (e.wins (Nat.succ_pos _) (fun i => reflect (Y i P) B x d) k)

theorem beatsMember (e : Menu u) (r : ∀ a, Improves (X a) (Y a))
    {T P} (t : Sound T P) {U} (w : Lift U) (f) {n} (h : 256 ≤ n) (g : 0 < f n)
    {a} (l : u (f n+1) a) {p v} (z : depth p ≤ n) (c : Solves (X a T U f) p n v) :
    v < assemble u X T U f n :=
  Nat.lt_of_lt_of_le (leap ((r a).preserves t) w f h g z c)
    (e.wins (Nat.succ_pos _) (fun i => amplify (X i T) U f n) l)

def short (n : Nat) (p : Cmd) := depth p ≤ n

theorem shortMenu : Menu short := by
  constructor
  · exact fun _ h => ⟨.ask,h⟩
  · exact fun h l => Nat.le_trans l h
  intro n g
  obtain ⟨b,a⟩ := Machine.boundOn (pool n) (fun p i => g p = i)
    (fun _ _ _ x y => x.symm.trans y)
  exact ⟨b,fun p w => a p (covers w) _ rfl⟩

end Levels

end
end TreeColors
