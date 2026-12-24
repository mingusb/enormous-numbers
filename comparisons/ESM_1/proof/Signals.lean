import Census


/- HarmonicsBase -/
namespace Harmonics
open Classical
noncomputable section

abbrev Stream := Nat → Bool

abbrev Bank := Stream → Prop

def mix (p : Stream) (i : Nat) : List Nat → Bool
  | [] => false
  | j :: js => xor (p (i+j)) (mix p i js)

def inside (k : Nat) (taps : List Nat) := ∀ j ∈ taps, j < k

def plays (p : Stream) (k : Nat) (taps : List Nat) :=
  ∀ i, p (i+k) = mix p i taps

def linear (p : Stream) := ∃ k t, inside k t ∧ plays p k t

/-- Different initial contents, one feedback rule for all outputs. -/
def score (B : Bank) (k : Nat) :=
  ∃ t, inside k t ∧ ∀ p, B p → linear p → plays p k t

def order (B : Bank) :=
  if h : ∃ k, score B k ∧ ∀ j, score B j → k ≤ j then
    choose h
  else 0
end
end Harmonics

/- HarmonicsBoxes -/
namespace Harmonics
open Classical
noncomputable section

abbrev Point.{u} := (A : Type u) × A

/-- A plug with a freely chosen carrier is interpreted uniformly. -/
inductive Jack where
  | unit | flag | bit | time | free
  | domain | small | family | member | space | point
  | tensor (a b : Jack)
  | bus (a : Jack)
  | map (a b : Jack)
deriving DecidableEq
open Jack

def port (Y : Type 2) : Jack → Type 3
  | .unit => ULift.{3} Unit
  | .flag => ULift.{3} Prop
  | .bit => ULift.{3} Bool
  | .time => ULift.{3} Nat
  | .free => ULift.{3} Y
  | .domain => ULift.{3} Type
  | .small => ULift.{3} Point.{0}
  | .family => ULift.{3} (Type 1)
  | .member => ULift.{3} Point.{1}
  | .space => Type 2
  | .point => Point.{2}
  | .tensor a b => port Y a × port Y b
  | .bus a => List (port Y a)
  | .map a b => port Y a → port Y b

abbrev Link (a b : Jack) := ∀ Y : Type 2, port Y a → port Y b

structure Box where
  src : Jack
  dst : Jack
  act : Link src dst

def pin (d : Jack) (v : ∀ Y, port Y d) : Box := ⟨.unit,d,fun Y _ => v Y⟩

def bases : List Jack :=
  [.unit,.flag,.bit,.time,.free,.domain,.small,.family,.member,.space,.point]

def first (a b : Jack) : Box := ⟨tensor a b,a,fun _ v => v.1⟩

def second (a b : Jack) : Box := ⟨tensor a b,b,fun _ v => v.2⟩

def plug (a b : Jack) : Box := ⟨tensor (.map a b) a,b,fun _ v => v.1 v.2⟩

def direct (a : Jack) : Box := ⟨a,a,fun _ x => x⟩

def erase (a : Jack) : Box := ⟨a,.unit,fun _ _ => ULift.up ()⟩

def equal (a : Jack) : Box := ⟨tensor a a,.flag,fun _ x => ULift.up (x.1 = x.2)⟩

def clear (a : Jack) : Box := pin (bus a) fun _ => []

def lead (a : Jack) : Box := ⟨tensor a (bus a),bus a,fun _ x => x.1 :: x.2⟩

def fitting : Jack → List Box
  | .map a b => [plug a b]
  | .tensor a b => [first a b,second a b]
  | _ => []

def common (s : List Jack) :=
  s.flatMap fun a => [direct a,erase a,equal a,clear a,lead a] ++
    (fitting a ++ s.flatMap fun b => [first a b,second a b,plug a b,direct (.map a b)])
end
end Harmonics

/- HarmonicsParts -/
namespace Harmonics
open Classical Jack
noncomputable section

def onBit := pin bit (fun _ => ULift.up true)

def offBit := pin bit (fun _ => ULift.up false)

def onFlag := pin flag (fun _ => ULift.up True)

def nor : Box := ⟨tensor flag flag,flag,fun _ v => ULift.up (¬(v.1.down ∨ v.2.down))⟩

def start := pin time (fun _ => ULift.up 0)

def tick : Box := ⟨time,time,fun _ v => ULift.up (v.down + 1)⟩

def smallOf : Box := ⟨small,domain,fun _ v => ULift.up v.down.1⟩

def memberOf : Box := ⟨member,family,fun _ v => ULift.up v.down.1⟩

def spaceOf : Box := ⟨point,space,fun _ v => v.1⟩

def embed {α : Type} (x : α) : Point.{2} := ⟨ULift.{2} α,ULift.up x⟩

def embedOne {α : Type 1} (x : α) : Point.{2} := ⟨ULift.{2} α,ULift.up x⟩

def embedTwo {α : Type 2} (x : α) : Point.{2} := ⟨α,x⟩

def clockIn : Box := ⟨time,point,fun _ x => embed x.down⟩

def bitIn : Box := ⟨bit,point,fun _ x => embed x.down⟩

def flagIn : Box := ⟨flag,point,fun _ x => embed x.down⟩

def domainIn : Box := ⟨domain,point,fun _ x => embedOne x.down⟩

def smallIn : Box := ⟨small,point,fun _ x => embedOne x.down⟩

def familyIn : Box := ⟨family,point,fun _ x => embedTwo x.down⟩

def memberIn : Box := ⟨member,point,fun _ x => embedTwo x.down⟩

def freeIn : Box := ⟨free,point,fun _ x => embedTwo x.down⟩

def busOf : Box := ⟨space,space,fun _ i => List i⟩

def mapOf : Box := ⟨tensor space space,space,fun _ i => i.1 → i.2⟩

/-- Internal evaluation on points in arbitrary spaces. -/
def observed (f x y : Point.{2}) :=
  ∃ g : x.1 → y.1, f = embedTwo g ∧ g x.2 = y.2

def appendable (x l r : Point.{2}) :=
  ∃ s : List x.1, l = embedTwo s ∧ r = embedTwo (x.2::s)

def behavior : Box := ⟨tensor point (tensor point point),flag,
  fun _ v => ULift.up (observed v.1 v.2.1 v.2.2)⟩

def send : Box := ⟨tensor point (tensor point point),flag,
  fun _ v => ULift.up (appendable v.1 v.2.1 v.2.2)⟩

def idle : Box := ⟨space,point,fun _ a => embedTwo ([] : List a)⟩

def fixed : List Box :=
  [onBit,offBit,onFlag,nor,start,tick,smallOf,memberOf,spaceOf,clockIn,
   bitIn,flagIn,domainIn,smallIn,familyIn,memberIn,freeIn,busOf,mapOf,behavior,send,idle]
end
end Harmonics

/- HarmonicsNetwork -/
namespace Harmonics
open Classical Jack
noncomputable section

def serial (a b : Box) : List Box :=
  if h : a.dst = b.src then
    [⟨a.src,b.dst,fun Y x => b.act Y (h ▸ a.act Y x)⟩]
  else []

def fork (a b : Box) : List Box :=
  if h : a.src = b.src then
    [⟨a.src,tensor a.dst b.dst,fun Y x => (a.act Y x,b.act Y (h ▸ x))⟩]
  else []

def socket : Box → List Box
  | ⟨.tensor a b,c,f⟩ => [⟨a,.map b c,fun Y x y => f Y (x,y)⟩]
  | _ => []

/-- Close a feedback port only when every external input admits
exactly one consistent value. The condition includes every carrier. -/
def stable {a b : Jack} (p : Link (.tensor a b) .flag) :=
  ∀ Y x, ∃ y, (p Y (x,y)).down ∧ ∀ z, (p Y (x,z)).down → y = z

def feedback : Box → List Box
  | ⟨.tensor a b,.flag,p⟩ =>
    if h : stable p then [⟨a,b,fun Y x => choose (h Y x)⟩] else []
  | _ => []

def ports (l : List Box) := l.flatMap (fun b => [b.src,b.dst])

def wire (l : List Box) :=
  l ++ common (ports l) ++ (l.flatMap socket ++ l.flatMap feedback) ++
    l.flatMap (fun a => l.flatMap fun b => serial a b ++ fork a b)

def rack : Nat → List Box
  | 0 => fixed ++ common bases
  | n+1 => wire (rack n)

def limit := fixed.length * fixed.length * fixed.length

/-- Observe the responses of the time-to-flag connections. -/
def output (f : Link time flag) : Stream :=
  fun i => decide (∃ Y, (f Y (ULift.up i)).down)

def bank : Bank := fun p =>
  ∃ f : Link time flag, (⟨time,flag,f⟩ : Box) ∈ rack limit ∧ p = output f

def demand := order bank
end
end Harmonics

/- ColorHarmonics -/
namespace TreeColors

/-- The least order of a single binary recurrence serving every
linearly recurrent output of the wiring diagram bank. -/
noncomputable def ninetyFourthEntry : Nat := Harmonics.demand
end TreeColors

/- HarmonicsMix -/
namespace Harmonics
noncomputable section

def batch (a : List Nat) (p : Stream) := fun i => mix p i a

theorem plus (p : Stream) (i) (a b) :
    mix p i (a ++ b) = xor (mix p i a) (mix p i b) := by
  induction a with
  | nil => simp [mix]
  | cons j a h => simp only [List.cons_append,mix,h,Bool.xor_assoc]

theorem delayed (p : Stream) (i d) (b) :
    mix p i (b.map (fun j => d+j)) = mix p (i+d) b := by
  induction b with
  | nil => rfl
  | cons j b h => simp only [List.map_cons,mix,← Nat.add_assoc,h]

theorem spread (p : Stream) (a) (i x) :
    mix (fun j => p (j+x)) i a = mix p (i+x) a := by
  induction a with
  | nil => rfl
  | cons j a h =>
    simp only [mix,h]
    rw [Nat.add_right_comm i j x]

theorem distributes (p q : Stream) (a) (i) :
    mix (fun j => xor (p j) (q j)) i a = xor (mix p i a) (mix q i a) := by
  induction a with
  | nil => rfl
  | cons j a h =>
    simp only [mix,h]
    cases p (i+j) <;> cases q (i+j) <;> cases mix p i a <;> cases mix q i a <;> rfl

theorem silent (a i) : mix (fun _ => false) i a = false := by
  induction a with
  | nil => rfl
  | cons j a h => simp [mix,h]

theorem commute (p : Stream) (i a b) :
    mix (batch b p) i a = mix (batch a p) i b := by
  induction a with
  | nil => exact (silent b i).symm
  | cons j a h =>
    have w : batch (j::a) p = fun k => xor (p (k+j)) (batch a p k) := rfl
    rw [mix,w,distributes,spread,h]
    rfl

def cross (a b : List Nat) := a.flatMap (fun j => b.map (fun k => j+k))

theorem expanded (p : Stream) (i) (a b) :
    mix p i (cross a b) = mix (batch b p) i a := by
  induction a with
  | nil => rfl
  | cons j a h =>
    rw [show cross (j::a) b = b.map (fun k => j+k) ++ cross a b from rfl,plus,h,delayed]
    rfl
end
end Harmonics

/- HarmonicsProduct -/
namespace Harmonics
open Classical
noncomputable section

def multiply (k l : Nat) (a b : List Nat) :=
  a.map (fun j => l+j) ++ (b.map (fun j => k+j) ++ cross a b)

theorem safe {k l a b} (ha : inside k a) (hb : inside l b) :
    inside (k+l) (multiply k l a b) := by
  intro j e
  simp only [multiply,List.mem_append,List.mem_map,cross,List.mem_flatMap] at e
  rcases e with ⟨v,t,rfl⟩ | ⟨v,t,rfl⟩ | ⟨u,v,w,z,rfl⟩
  · have := ha _ t
    omega
  · have := hb _ t
    omega
  have := ha _ v
  have := hb _ z
  omega

theorem combined {k l a b p} (h : plays p k a ∨ plays p l b) :
    plays p (k+l) (multiply k l a b) := by
  intro i
  rw [multiply,plus,plus,delayed,delayed,expanded]
  rcases h with h|h
  · have e : batch a p = fun i => p (i+k) := funext fun j => (h j).symm
    rw [commute,e,spread,← h,Nat.add_comm k l,Nat.add_assoc]
    simp
  have e : batch b p = fun i => p (i+l) := funext fun j => (h j).symm
  rw [e,spread,← h,Nat.add_assoc]
  generalize mix p (i+l) a = f
  cases f <;> cases p (i+(k+l)) <;> rfl

def small (B : Bank) := ∃ l : List Stream, ∀ p, B p → p ∈ l

theorem united (l : List Stream) :
    ∃ k t, inside k t ∧ ∀ p ∈ l, linear p → plays p k t := by
  induction l with
  | nil => exact ⟨0,[],by simp [inside],by simp⟩
  | cons p s ih =>
    obtain ⟨k,a,ha,wa⟩ := ih
    by_cases h : linear p
    · obtain ⟨j,b,hb,wb⟩ := h
      refine ⟨_,_,safe ha hb,?_⟩
      intro q m u
      apply combined
      rcases List.mem_cons.mp m with e|v
      · subst q
        exact .inr wb
      exact .inl (wa _ v u)
    refine ⟨k,a,ha,?_⟩
    intro q m u
    exact wa _ ((List.mem_cons.mp m).resolve_left (fun e => h (e ▸ u))) u

theorem minimal {P : Nat → Prop} (p : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k,h⟩ := p
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases w : ∃ j, j < k ∧ P j
    · obtain ⟨j,e,q⟩ := w
      exact ih j e q
    exact ⟨k,h,fun j q => Nat.le_of_not_gt fun t => w ⟨j,t,q⟩⟩

theorem optimal {B} (h : small B) :
    score B (order B) ∧ ∀ j, score B j → order B ≤ j := by
  obtain ⟨l,g⟩ := h
  obtain ⟨k,a,u,p⟩ := united l
  have e := minimal (P:=score B) ⟨k,a,u,fun t w => p t (g _ w)⟩
  rw [order,dite_eq_left e]
  exact choose_spec e
end
end Harmonics

/- HarmonicsJoint -/
namespace Harmonics
noncomputable section

def pulse (d : Nat) : Stream := fun i => decide (i = d)

def train (d : Nat) : Stream := fun i => decide (i % (d+1) = d)

theorem pulseLine (d) : plays (pulse d) (d+1) [] := by
  intro i
  simp [pulse,mix,show i+(d+1) ≠ d from by omega]

theorem trainLine (d) : plays (train d) (d+1) [0] := by
  intro i
  simp [mix,train,Nat.add_mod_right]

theorem pulseLinear (d) : linear (pulse d) := ⟨_,_,by simp [inside],pulseLine d⟩

theorem trainLinear (d) : linear (train d) := ⟨_,_,by simp [inside],trainLine d⟩

theorem sameWindow {k t p q i} (w : inside k t)
    (h : ∀ j, j < k → p (i+j) = q (i+j)) : mix p i t = mix q i t := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    rw [mix,mix,h j (w j (by simp)),ih (fun j m => w j (by simp [m]))]

theorem forced {k t p q i} (w : inside k t) (a : plays p k t) (b : plays q k t)
    (h : ∀ j, j < k → p (i+j) = q (i+j)) : p (i+k) = q (i+k) :=
  (a i).trans ((sameWindow w h).trans (b i).symm)

theorem startSame {i d : Nat} (h : i < 2*d+1) : pulse d i = train d i := by
  by_cases t : i < d+1
  · simp only [train,pulse,Nat.mod_eq_of_lt t]
  have e : i = i-(d+1)+(d+1) := by omega
  have r : i % (d+1) = i-(d+1) :=
    (congrArg (fun j => j%(d+1)) e).trans
      ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt (by omega)))
  simp [pulse,train,r,show i ≠ d from by omega,show i-(d+1) ≠ d from by omega]

theorem diverge (d : Nat) : pulse d (2*d+1) ≠ train d (2*d+1) := by
  rw [show 2*d+1 = d+(d+1) from by omega]
  simp [pulse,train,Nat.add_mod_right,Nat.mod_eq_of_lt (Nat.lt_succ_self d)]

theorem joint {k t d} (w : inside k t) (a : plays (pulse d) k t) (b : plays (train d) k t) :
    2 * (d+1) ≤ k := by
  apply Nat.le_of_not_gt
  intro hn
  let i := 2*d+1-k
  have e : i+k = 2*d+1 := by unfold i; omega
  have v := forced (i:=i) w a b (fun j l => startSame (by omega))
  rw [e] at v
  exact diverge _ v

theorem solo {k t d p} (w : inside k t) (a : plays p k t)
    (b : ∀ i, i < d → p i = false) (u : p d = true) : d+1 ≤ k := by
  apply Nat.le_of_not_gt
  intro r
  have q : plays (fun _ => false) k t := fun i => (silent t i).symm
  have s := forced (i:=d-k) w a q (fun j h => b _ (by omega))
  rw [Nat.sub_add_cancel (by omega : k ≤ d),u] at s
  contradiction

theorem singles (d) : order (fun p => p = pulse d) = d+1 ∧
    order (fun p => p = train d) = d+1 := by
  have h (p : Stream) : small (fun q => q = p) := ⟨[p],by simp⟩
  have a (p : Stream) (t) (s : inside (d+1) t) (e : plays p (d+1) t)
      (b : ∀ i, i < d → p i = false) (u : p d = true) : order (fun q => q = p) = d+1 := by
    obtain ⟨⟨t',v,g⟩,z⟩ := optimal (h p)
    exact Nat.le_antisymm (z _ ⟨t,s,by rintro _ rfl _; exact e⟩)
      (solo v (g _ rfl ⟨_,_,s,e⟩) b u)
  constructor
  · exact a _ _ (by simp [inside]) (pulseLine d)
      (by intro i l; simp [pulse,Nat.ne_of_lt l]) (by simp [pulse])
  exact a _ _ (by simp [inside]) (trainLine d)
    (by intro i l; simp [train,Nat.mod_eq_of_lt (by omega : i < d+1),Nat.ne_of_lt l])
    (by simp [train,Nat.mod_eq_of_lt (Nat.lt_succ_self d)])

def duo (d : Nat) : Bank := fun p => p = pulse d ∨ p = train d

theorem requires {B d} (h : small B) (u : B (pulse d)) (v : B (train d)) :
    2 * (d+1) ≤ order B := by
  obtain ⟨t,w,a⟩ := (optimal h).1
  exact joint w (a _ u (pulseLinear d)) (a _ v (trainLinear d))

theorem duetExact (d) : order (duo d) = 2 * (d+1) := by
  have h : small (duo d) := ⟨[pulse d,train d],by simp [duo]⟩
  apply Nat.le_antisymm _ (requires h (.inl rfl) (.inr rfl))
  rw [Nat.two_mul]
  apply (optimal h).2
  refine ⟨_,safe (a:=[]) (b:=[0]) (by simp [inside]) (by simp [inside]),?_⟩
  rintro p (rfl|rfl) _
  · exact combined (.inl (pulseLine d))
  exact combined (.inr (trainLine d))
end
end Harmonics

/- HarmonicsSupply -/
namespace Harmonics
open Classical Jack
noncomputable section

def reading : Box → Stream
  | ⟨.time,.flag,f⟩ => output f
  | _ => fun _ => false

theorem finiteBank : small bank := by
  refine ⟨(rack limit).map reading,?_⟩
  rintro p ⟨f,e,rfl⟩
  exact List.mem_map.mpr ⟨⟨time,flag,f⟩,e,rfl⟩

theorem minimum : score bank demand ∧ ∀ j, score bank j → demand ≤ j :=
  optimal finiteBank

def stocked (b : Box) (n : Nat) := b ∈ rack n

def available (j : Jack) (n : Nat) := j ∈ ports (rack n)
variable {a b : Box} {k n m : Nat} {i j t : Jack}

theorem stocked.more (h : stocked b n) : stocked b (n+1) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem stocked.grow (h : stocked b n) (v : n ≤ m) : stocked b m := by
  induction v with
  | refl => exact h
  | step _ ih => exact ih.more

theorem stocked.left (h : stocked b n) : available b.src n :=
  List.mem_flatMap.mpr ⟨_,h,by simp⟩

theorem stocked.right (h : stocked b n) : available b.dst n :=
  List.mem_flatMap.mpr ⟨_,h,by simp⟩

theorem available.grow (h : available j n) (v : n ≤ m) : available j m := by
  obtain ⟨b,e,q⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨b,stocked.grow e v,q⟩

theorem primitive (e : b ∈ fixed) : stocked b 0 := List.mem_append_left _ e

theorem ready (s : j ∈ bases) : available j 0 := by
  have h : stocked (direct j) 0 :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,s,List.mem_append_left _ (by simp)⟩)
  exact h.left

theorem available.equip (u : available j n)
    (s : b ∈ [direct j,erase j,equal j,clear j,lead j]) : stocked b (n+1) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨j,u,List.mem_append_left _ s⟩)))

theorem available.both (u : available i n) (v : available j m)
    (s : b ∈ [first i j,second i j,plug i j,direct (.map i j)]) :
    stocked b (max n m+1) := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i,u.grow (Nat.le_max_left _ _),List.mem_append_right _ (List.mem_append_right _ ?_)⟩)))
  exact List.mem_flatMap.mpr ⟨j,v.grow (Nat.le_max_right _ _),s⟩

theorem available.fit (u : available j n) (s : b ∈ fitting j) : stocked b (n+1) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨j,u,List.mem_append_right _ (List.mem_append_left _ s)⟩)))

theorem available.product (u : available i n) (v : available j m) :
    available (tensor i j) (max n m+1) :=
  (u.both v (b:=first i j) (by simp)).left

theorem available.arrow (u : available i n) (v : available j m) :
    available (.map i j) (max n m+1) :=
  (u.both v (b:=direct (.map i j)) (by simp)).left

theorem available.list (u : available i n) : available (bus i) (n+1) :=
  (u.equip (b:=clear i) (by simp)).right

theorem stocked.splice {c} (u : stocked a n) (v : stocked b m)
    (s : c ∈ serial a b ++ fork a b) : stocked c (max n m + 1) :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,u.grow (Nat.le_max_left _ _),
    List.mem_flatMap.mpr ⟨_,v.grow (Nat.le_max_right _ _),s⟩⟩)

theorem stockSeq {p : Link i j} {q : Link j t}
    (u : stocked ⟨i,j,p⟩ n) (v : stocked ⟨j,t,q⟩ m) :
    stocked ⟨i,t,fun Y x => q Y (p Y x)⟩ (max n m + 1) :=
  u.splice v (List.mem_append_left _ (by simp [serial]))

theorem stockPair {p : Link i j} {q : Link i t}
    (u : stocked ⟨i,j,p⟩ n) (v : stocked ⟨i,t,q⟩ m) :
    stocked ⟨i,tensor j t,fun Y x => (p Y x,q Y x)⟩ (max n m + 1) :=
  u.splice v (List.mem_append_right _ (by simp [fork]))

theorem stockCurry {p : Link (tensor i j) t} (u : stocked ⟨tensor i j,t,p⟩ n) :
    stocked ⟨i,.map j t,fun Y x y => p Y (x,y)⟩ (n+1) :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_,u,List.mem_cons_self⟩)))
end
end Harmonics

/- HarmonicsAdapt -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w

abbrev Sorts.{k} := Type 2 → Type k

abbrev fixedAt (α : Type u) : Sorts.{u} := fun _ => α

abbrev varying : Sorts.{2} := fun Y => Y

abbrev wires (F : Sorts.{u}) (G : Sorts.{v}) := fun Y => F Y → G Y

abbrev bundle (F : Sorts.{u}) (G : Sorts.{v}) := fun Y => F Y × G Y

abbrev buses (F : Sorts.{u}) := fun Y => List (F Y)

class Pass (F : Sorts.{u}) where
  rail : Jack
  pack : ∀ Y, F Y → port Y rail
  read : ∀ Y, port Y rail → F Y
  back : ∀ Y x, read Y (pack Y x) = x
  forth : ∀ Y x, pack Y (read Y x) = x

abbrev jack (F : Sorts.{u}) [Pass F] := Pass.rail (F:=F)

abbrev code (F : Sorts.{u}) [Pass F] := Pass.pack (F:=F)

abbrev raw (F : Sorts.{u}) [Pass F] := Pass.read (F:=F)

instance : Pass (fixedAt Unit) := ⟨.unit,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass (fixedAt Bool) := ⟨.bit,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass (fixedAt Prop) := ⟨.flag,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass (fixedAt Nat) := ⟨.time,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass varying := ⟨.free,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass (fixedAt Type) := ⟨.domain,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass (fixedAt Point.{0}) := ⟨.small,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass (fixedAt (Type 1)) := ⟨.family,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass (fixedAt Point.{1}) := ⟨.member,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass (fixedAt (Type 2)) := ⟨.space,fun _ => id,fun _ => id,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Pass (fixedAt Point.{2}) := ⟨.point,fun _ => id,fun _ => id,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance (F : Sorts.{u}) (G : Sorts.{v}) [Pass F] [Pass G] : Pass (bundle F G) where
  rail := tensor (jack F) (jack G)
  pack Y v := (code F Y v.1,code G Y v.2)
  read Y v := (raw F Y v.1,raw G Y v.2)
  back Y v := by simp only [code,raw,Pass.back]
  forth Y v := by simp only [code,raw,Pass.forth]; rfl

instance (F : Sorts.{u}) (G : Sorts.{v}) [Pass F] [Pass G] : Pass (wires F G) where
  rail := .map (jack F) (jack G)
  pack Y f x := code G Y (f (raw F Y x))
  read Y f x := raw G Y (f (code F Y x))
  back Y f := funext fun x => by simp only [code,raw,Pass.back]
  forth Y f := funext fun x => by simp only [code,raw,Pass.forth]

instance (F : Sorts.{u}) [Pass F] : Pass (buses F) where
  rail := bus (jack F)
  pack Y := List.map (code F Y)
  read Y := List.map (raw F Y)
  back Y x := by
    rw [List.map_map]
    induction x <;> simp_all only [List.map_nil,List.map_cons,Function.comp_apply,code,raw,Pass.back]
  forth Y x := by
    change List (port Y (jack F)) at x
    rw [List.map_map]
    induction x <;> simp_all only [List.map_nil,List.map_cons,Function.comp_apply,code,raw,Pass.forth] <;> rfl
end
end Harmonics

/- HarmonicsLinks -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}

def Form (A : Sorts.{v}) [Pass A] := available (jack A)

def box (f : ∀ Y, I Y → F Y) : Box :=
  ⟨jack I,jack F,fun Y u => code F Y (f Y (raw I Y u))⟩

def Fed (x : ∀ Y, I Y → F Y) (n : Nat) :=
  stocked (box (I:=I) (F:=F) x) n

theorem Form.grow (u : Form F n) (h : n ≤ m) : Form F m := available.grow u h

theorem Form.pair (u : Form F n) (v : Form G m) : Form (bundle F G) (max n m+1) :=
  available.product u v

theorem Form.map (u : Form F n) (v : Form G m) : Form (wires F G) (max n m+1) :=
  available.arrow u v

theorem Form.list (u : Form F n) : Form (buses F) (n+1) := available.list u

theorem Fed.dst (s : Fed (I:=I) (F:=F) x n) : Form F n := stocked.right s

theorem Fed.grow (s : Fed (I:=I) (F:=F) x n) (h : n ≤ m) :
    Fed (I:=I) (F:=F) x m := stocked.grow s h

theorem Fed.link (s : Fed (I:=I) (F:=F) x n) (t : Fed (I:=F) (F:=G) f m) :
    Fed (I:=I) (F:=G) (fun Y i => f Y (x Y i)) (max n m+1) := by
  unfold Fed box at *
  have h := stockSeq s t
  simp only [raw,code,Pass.back] at h
  exact h

theorem Fed.pair (s : Fed (I:=I) (F:=F) x n) (t : Fed (I:=I) (F:=G) y m) :
    Fed (I:=I) (F:=bundle F G) (fun Y i => (x Y i,y Y i)) (max n m+1) :=
  stockPair s t

theorem Form.self (s : Form F n) :
    Fed (I:=F) (F:=F) (fun _ v => v) (n+1) := by
  unfold Fed box
  simp only [raw,code,Pass.forth]
  exact available.equip s (b:=direct (jack F)) (by simp)

theorem Form.erase (s : Form F n) :
    Fed (I:=F) (F:=fixedAt Unit) (fun _ _ => ()) (n+1) :=
  available.equip s (b:=Harmonics.erase (jack F)) (by simp)

theorem Form.const (u : Form I n) {v : ∀ Y, F Y}
    (s : Fed (I:=fixedAt Unit) (F:=F) (fun Y _ => v Y) m) :
    Fed (I:=I) (F:=F) (fun Y _ => v Y) (max (n+1) m+1) :=
  u.erase.link s
end
end Harmonics

/- HarmonicsCalls -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}

theorem Fed.lam {g : ∀ Y, I Y × F Y → G Y}
    (h : Fed (I:=bundle I F) (F:=G) g n) :
    Fed (I:=I) (F:=wires F G) (fun Y i a => g Y (i,a)) (n+1) :=
  stockCurry (i:=jack I) (j:=jack F) (t:=jack G) h

theorem Form.plug (s : Form (wires F G) n) :
    Fed (I:=bundle (wires F G) F) (F:=G) (fun _ v => v.1 v.2) (n+1) := by
  let a := jack F
  let b := jack G
  have z := available.fit s (b:=Harmonics.plug a b) List.mem_cons_self
  change stocked ⟨tensor (.map a b) a,b,fun Y v =>
    code G Y (raw G Y (v.1 (code F Y (raw F Y v.2))))⟩ _
  simp only [raw,code,Pass.forth]
  exact z

theorem Fed.ap {g : ∀ Y, I Y → F Y → G Y}
    (p : Fed (I:=I) (F:=wires F G) g n) (s : Fed (I:=I) (F:=F) x m) :
    Fed (I:=I) (F:=G) (fun Y i => g Y i (x Y i)) (max n m+2) :=
  ((p.pair s).link p.dst.plug).grow (by omega)

theorem Form.left (s : Form (bundle F G) n) :
    Fed (I:=bundle F G) (F:=F) (fun _ v => v.1) (n+1) := by
  change stocked ⟨tensor (jack F) (jack G),jack F,fun Y v => code F Y (raw F Y v.1)⟩ _
  simp only [raw,code,Pass.forth]
  exact available.fit s (b:=first (jack F) (jack G)) List.mem_cons_self

theorem Form.right (s : Form (bundle F G) n) :
    Fed (I:=bundle F G) (F:=G) (fun _ v => v.2) (n+1) := by
  change stocked ⟨tensor (jack F) (jack G),jack G,fun Y v => code G Y (raw G Y v.2)⟩ _
  simp only [raw,code,Pass.forth]
  exact available.fit s (b:=second (jack F) (jack G))
    (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Fed.first {g : ∀ Y, I Y → F Y × G Y} (s : Fed (I:=I) (F:=bundle F G) g n) :
    Fed (I:=I) (F:=F) (fun Y i => (g Y i).1) (n+2) :=
  (s.link s.dst.left).grow (by omega)

theorem Fed.second {g : ∀ Y, I Y → F Y × G Y} (s : Fed (I:=I) (F:=bundle F G) g n) :
    Fed (I:=I) (F:=G) (fun Y i => (g Y i).2) (n+2) :=
  (s.link s.dst.right).grow (by omega)
end
end Harmonics

/- HarmonicsFeedback -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}

abbrev Flag := fixedAt Prop

abbrev Clock := fixedAt Nat

abbrev Flagged (I : Sorts.{u}) [Pass I] (p : ∀ Y, I Y → Prop) :=
  Fed (I:=I) (F:=Flag) p

theorem stockFeedback {i j} {p : Link (tensor i j) flag}
    {f : Link i j} (s : stocked ⟨tensor i j,flag,p⟩ n)
    (h : ∀ Y x y, (p Y (x,y)).down ↔ f Y x = y) :
    stocked ⟨i,j,f⟩ (n+1) := by
  have t : stable p := fun Y v => ⟨f Y v,(h _ _ _).mpr rfl,fun y => (h _ _ y).mp⟩
  have e : (fun Y v => choose (t Y v)) = f :=
    funext fun Y => funext fun v => ((h Y v _).mp (choose_spec (t Y v)).1).symm
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,s,?_⟩)))
  rw [feedback,dite_eq_left t]
  exact List.mem_singleton.mpr (congrArg (Box.mk i j) e.symm)

theorem Form.solves {p : ∀ Y, I Y × F Y → Prop} {a : ∀ Y, I Y → F Y}
    (_ : Form F m) (s : Flagged (bundle I F) p n)
    (e : ∀ Y i y, p Y (i,y) ↔ a Y i = y) :
    Fed (I:=I) (F:=F) a (n+1) := by
  apply stockFeedback (i:=jack I) (j:=jack F) s
  intro Y x y
  change p Y (raw I Y x,raw F Y y) ↔ code F Y (a Y (raw I Y x)) = y
  rw [e]
  constructor
  · intro h
    rw [h]
    exact Pass.forth Y y
  intro h
  rw [← h]
  exact (Pass.back _ _).symm

theorem Fed.is {z : ∀ Y, I Y → F Y} (s : Fed (I:=I) (F:=F) x n)
    (t : Fed (I:=I) (F:=F) z m) :
    Flagged I (fun Y i => x Y i = z Y i) (max n m + 2) := by
  have q := available.equip (j:=jack F) s.dst (b:=equal (jack F)) (by simp)
  have r := stockSeq (s.pair t) q
  have c (Y) (a b : F Y) : (code F Y a = code F Y b) = (a = b) := by
    apply propext
    exact ⟨fun v => by simpa only [code,Pass.back] using congrArg (raw F Y) v,congrArg _⟩
  change stocked ⟨jack I,.flag,fun Y i => ULift.up
    (code F Y (x Y (raw I Y i)) = code F Y (z Y (raw I Y i)))⟩ _ at r
  simp only [c] at r
  exact r.grow (by omega)
end
end Harmonics

/- HarmonicsContext -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}

/-- All the incoming wires are available at some finite stage. -/
structure Desk (A : Sorts.{u}) [Pass A] where
  stage : Nat
  found : Form A stage

def Desk.with (e : Desk I) (a : Form F n) : Desk (bundle I F) :=
  ⟨_,e.found.pair a⟩

/-- A bound on the number of extra rounds given the incoming port. -/
def Gate (_ : Desk I) {F : Sorts.{v}} [Pass F] (x : ∀ Y, I Y → F Y) (n : Nat) :=
  ∀ ⦃r⦄, Form I r → Fed (I:=I) (F:=F) x (r+n)
variable {e : Desk I}

theorem Gate.grow (p : Gate (F:=F) e x n) (w : n ≤ m) : Gate (F:=F) e x m :=
  fun _ h => (p h).grow (by omega)

theorem Gate.congr {z : ∀ Y, I Y → F Y} (p : Gate (F:=F) e x n)
    (v : ∀ Y i, x Y i = z Y i) : Gate (F:=F) e z n := by
  rw [← funext fun Y => funext (v Y)]
  exact p

theorem Gate.under (p : Gate (F:=F) e x n) (d : Form G m) :
    Gate (F:=F) (e.with d) (fun Y i => x Y i.1) (n+2) :=
  fun _ h => (h.left.link (p h.left.dst)).grow (by omega)

theorem Form.here (d : Form F m) (e : Desk I) :
    Gate (F:=F) (e.with d) (fun _ i => i.2) 1 :=
  fun _ h => h.right

theorem Gate.pair (p : Gate (F:=F) e x n) (q : Gate (F:=G) e y m) :
    Gate (F:=bundle F G) e (fun Y i => (x Y i,y Y i)) (max n m + 1) :=
  fun _ h => ((p h).pair (q h)).grow (by omega)

theorem Gate.first {a : ∀ Y, I Y → F Y × G Y} (p : Gate (F:=bundle F G) e a n) :
    Gate (F:=F) e (fun Y i => (a Y i).1) (n+2) :=
  fun _ h => (p h).first.grow (by omega)

theorem Gate.second {a : ∀ Y, I Y → F Y × G Y} (p : Gate (F:=bundle F G) e a n) :
    Gate (F:=G) e (fun Y i => (a Y i).2) (n+2) :=
  fun _ h => (p h).second.grow (by omega)

theorem Gate.ap {g : ∀ Y, I Y → F Y → G Y} (p : Gate (F:=wires F G) e g n)
    (q : Gate (F:=F) e x m) : Gate (F:=G) e (fun Y i => g Y i (x Y i)) (max n m+2) :=
  fun _ h => ((p h).ap (q h)).grow (by omega)

theorem Gate.link (p : Gate (F:=F) e x n) (q : Fed (I:=F) (F:=G) f m) :
    Gate (F:=G) e (fun Y i => f Y (x Y i)) (max n m + 1) :=
  fun _ h => ((p h).link q).grow (by omega)

theorem Gate.source (e : Desk I) {v : ∀ Y, F Y}
    (s : Fed (I:=fixedAt Unit) (F:=F) (fun Y _ => v Y) m) :
    Gate (F:=F) e (fun Y _ => v Y) (m+2) :=
  fun _ h => (h.const s).grow (by omega)

theorem Form.abstract (d : Form F k) (_ : Form G m)
    {g : ∀ Y, I Y × F Y → G Y} (p : Gate (F:=G) (e.with d) g n) :
    Gate (F:=wires F G) e (fun Y i a => g Y (i,a)) (n+k+2) :=
  fun _ h => (p (h.pair d)).lam.grow (by omega)

theorem Form.solve {g : ∀ Y, I Y × F Y → Prop} {a : ∀ Y, I Y → F Y}
    (d : Form F k) (p : Gate (F:=Flag) (e.with d) g n)
    (e' : ∀ Y i y, g Y (i,y) ↔ a Y i = y) :
    Gate (F:=F) e a (n+k+2) :=
  fun _ h => (d.solves (p (h.pair d)) e').grow (by omega)
end
end Harmonics

/- HarmonicsLogic -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}

theorem Form.truth : Form Flag 0 := ready (j:=.flag) (by simp [bases])

theorem Form.bit : Form (fixedAt Bool) 0 := ready (j:=.bit) (by simp [bases])

theorem Form.num : Form Clock 0 := ready (j:=.time) (by simp [bases])

theorem Form.obj : Form varying 0 := ready (j:=.free) (by simp [bases])

theorem Form.fam : Form (fixedAt Type) 0 := ready (j:=.domain) (by simp [bases])

theorem Form.element : Form (fixedAt Point.{0}) 0 := ready (j:=.small) (by simp [bases])

theorem Form.classOf : Form (fixedAt (Type 1)) 0 := ready (j:=.family) (by simp [bases])

theorem Form.member : Form (fixedAt Point.{1}) 0 := ready (j:=.member) (by simp [bases])

theorem Form.space : Form (fixedAt (Type 2)) 0 := ready (j:=.space) (by simp [bases])

theorem Form.point : Form (fixedAt Point.{2}) 0 := ready (j:=.point) (by simp [bases])

theorem Gate.test {z : ∀ Y, I Y → F Y} (s : Gate (F:=F) e x n) (t : Gate (F:=F) e z m) :
    Gate (F:=Flag) e (fun Y i => x Y i = z Y i) (max n m + 2) :=
  fun _ h => ((s h).is (t h)).grow (by omega)

theorem Gate.logic (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => ¬(p Y i ∨ q Y i)) (max n m+2) := by
  have f : Fed (I:=bundle Flag Flag) (F:=Flag) (fun _ v => ¬(v.1 ∨ v.2)) 0 :=
    primitive (b:=nor) (by simp [fixed])
  exact ((a.pair b).link f).grow (by omega)

theorem Gate.neg (a : Gate (F:=Flag) e p n) :
    Gate (F:=Flag) e (fun Y i => ¬p Y i) (n+2) :=
  ((a.logic a).grow (by omega : max n n+2 ≤ n+2)).congr fun _ _ => by simp

theorem Gate.or (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => p Y i ∨ q Y i) (max n m+4) :=
  (a.logic b).neg.congr fun _ _ => propext not_not

theorem Gate.and (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => p Y i ∧ q Y i) (max n m+4) := by
  apply Gate.grow
  · exact (a.neg.logic b.neg).congr fun _ _ => by simp
  omega

theorem Gate.imp (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => p Y i → q Y i) (max n m+6) := by
  apply Gate.grow
  · exact (a.neg.or b).congr fun _ _ => propext or_iff_not_imp_left |>.trans (by simp)
  omega

theorem Gate.iff (a : Gate (F:=Flag) e p n) (b : Gate (F:=Flag) e q m) :
    Gate (F:=Flag) e (fun Y i => p Y i ↔ q Y i) (max n m+2) :=
  (a.test b).congr fun _ _ => propext ⟨fun h => h ▸ Iff.rfl,propext⟩

theorem Gate.trueVal (e : Desk I) : Gate (F:=Flag) e (fun _ _ => True) 2 :=
  Gate.source (v:=fun _ => True) e (primitive (b:=onFlag) (by simp [fixed]))

theorem Form.every {g : ∀ Y, I Y × F Y → Prop} (d : Form F k)
    (s : Gate (F:=Flag) (e.with d) g n) :
    Gate (F:=Flag) e (fun Y i => ∀ x : F Y, g Y (i,x)) (n+k+6) := by
  let a := d.abstract Form.truth s
  let b := d.abstract Form.truth (Gate.trueVal (e.with d))
  apply Gate.grow
  · exact (a.test b).congr fun _ _ => by simp [funext_iff]
  omega

theorem Form.some {g : ∀ Y, I Y × F Y → Prop} (d : Form F k)
    (s : Gate (F:=Flag) (e.with d) g n) :
    Gate (F:=Flag) e (fun Y i => ∃ x : F Y, g Y (i,x)) (n+k+10) := by
  apply Gate.grow
  · exact (d.every s.neg).neg.congr fun _ _ => by simp
  omega
end
end Harmonics

/- HarmonicsKeys -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}

theorem Gate.ite {z : ∀ Y, I Y → F Y} [v : ∀ Y i, Decidable (p Y i)]
    (a : Gate (F:=Flag) e p k) (b : Gate (F:=F) e x n) (c : Gate (F:=F) e z m) :
    Gate (F:=F) e (fun Y i => if p Y i then x Y i else z Y i) (2 * max (max n m) k + 20) := by
  intro r h
  have d := (b h).dst
  let y := d.here e
  have s := ((a.under d).and ((b.under d).test y)).or
      ((a.under d).neg.and ((c.under d).test y))
  refine (d.solves (I:=I) (s (h.pair d)) ?_).grow ?_
  · intro Y i j
    dsimp only
    by_cases hp : p Y i <;> simp [hp]
  omega

theorem Gate.zero (e : Desk I) : Gate (F:=Clock) e (fun _ _ => 0) 2 :=
  Gate.source (v:=fun _ => 0) e (primitive (b:=start) (by simp [fixed]))

theorem Gate.succ {a : ∀ Y, I Y → Nat} (t : Gate (F:=Clock) e a n) :
    Gate (F:=Clock) e (fun Y i => (a Y i).succ) (n+1) := by
  have c : Fed (I:=Clock) (F:=Clock) (fun _ i => i.succ) 0 :=
    primitive (b:=tick) (by simp [fixed])
  exact (t.link c).grow (by omega)

theorem Gate.nat (j : Nat) (e : Desk I) :
    Gate (F:=Clock) e (fun _ _ => j) (2+j) := by
  induction j with
  | zero => exact Gate.zero e
  | succ _ h => exact h.succ

theorem Gate.nil (d : Form F n) (e : Desk I) :
    Gate (F:=buses F) e (fun _ _ => []) (n+3) :=
  Gate.source (v:=fun _ => []) e (available.equip d (b:=clear (jack F)) (by simp))

theorem Gate.cons {b : ∀ Y, I Y → List (F Y)} (s : Gate (F:=F) e x n)
    (t : Gate (F:=buses F) e b m) :
    Gate (F:=buses F) e (fun Y i => x Y i :: b Y i) (max n m + 2) := by
  intro r h
  have z := available.equip (j:=jack F) (s h).dst (b:=lead (jack F)) (by simp)
  have w := stockSeq ((s h).pair (t h)) z
  exact w.grow (by omega)
end
end Harmonics

/- HarmonicsPrimitives -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}

theorem Gate.trueBit (e : Desk I) : Gate (F:=fixedAt Bool) e (fun _ _ => true) 2 :=
  Gate.source (v:=fun _ => true) e (primitive (b:=onBit) (by simp [fixed]))

theorem Gate.base {u : ∀ Y, I Y → Point.{0}} (a : Gate (F:=fixedAt Point.{0}) e u n) :
    Gate (F:=fixedAt Type) e (fun Y i => (u Y i).1) (n+1) := by
  have h : Fed (I:=fixedAt Point.{0}) (F:=fixedAt Type) (fun _ v => v.1) 0 :=
    primitive (b:=smallOf) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.fiber {u : ∀ Y, I Y → Point.{1}} (a : Gate (F:=fixedAt Point.{1}) e u n) :
    Gate (F:=fixedAt (Type 1)) e (fun Y i => (u Y i).1) (n+1) := by
  have h : Fed (I:=fixedAt Point.{1}) (F:=fixedAt (Type 1)) (fun _ v => v.1) 0 :=
    primitive (b:=memberOf) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.home {u : ∀ Y, I Y → Point.{2}} (a : Gate (F:=fixedAt Point.{2}) e u n) :
    Gate (F:=fixedAt (Type 2)) e (fun Y i => (u Y i).1) (n+1) := by
  have h : Fed (I:=fixedAt Point.{2}) (F:=fixedAt (Type 2)) (fun _ v => v.1) 0 :=
    primitive (b:=spaceOf) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.natural {u : ∀ Y, I Y → Nat} (a : Gate (F:=fixedAt Nat) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embed (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Nat) (F:=fixedAt Point.{2}) (fun _ v => embed v) 0 :=
    primitive (b:=clockIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.assertion {u : ∀ Y, I Y → Prop} (a : Gate (F:=fixedAt Prop) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embed (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Prop) (F:=fixedAt Point.{2}) (fun _ v => embed v) 0 :=
    primitive (b:=flagIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.object {u : ∀ Y, I Y → Type} (a : Gate (F:=fixedAt Type) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedOne (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Type) (F:=fixedAt Point.{2}) (fun _ v => embedOne v) 0 :=
    primitive (b:=domainIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.item {u : ∀ Y, I Y → Point.{0}} (a : Gate (F:=fixedAt Point.{0}) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedOne (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Point.{0}) (F:=fixedAt Point.{2}) (fun _ v => embedOne v) 0 :=
    primitive (b:=smallIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.level {u : ∀ Y, I Y → (Type 1)} (a : Gate (F:=fixedAt (Type 1)) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedTwo (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt (Type 1)) (F:=fixedAt Point.{2}) (fun _ v => embedTwo v) 0 :=
    primitive (b:=familyIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.higher {u : ∀ Y, I Y → Point.{1}} (a : Gate (F:=fixedAt Point.{1}) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedTwo (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt Point.{1}) (F:=fixedAt Point.{2}) (fun _ v => embedTwo v) 0 :=
    primitive (b:=memberIn) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.series {u : ∀ Y, I Y → (Type 2)} (a : Gate (F:=fixedAt (Type 2)) e u n) :
    Gate (F:=fixedAt (Type 2)) e (fun Y i => List (u Y i)) (n+1) := by
  have h : Fed (I:=fixedAt (Type 2)) (F:=fixedAt (Type 2)) (fun _ v => List v) 0 :=
    primitive (b:=busOf) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.emptyBus {u : ∀ Y, I Y → (Type 2)} (a : Gate (F:=fixedAt (Type 2)) e u n) :
    Gate (F:=fixedAt Point.{2}) e (fun Y i => embedTwo ([] : List (u Y i))) (n+1) := by
  have h : Fed (I:=fixedAt (Type 2)) (F:=fixedAt Point.{2}) (fun _ v => embedTwo ([] : List v)) 0 :=
    primitive (b:=idle) (by simp [fixed])
  exact (a.link h).grow (by omega)

theorem Gate.hom {a b : ∀ Y, I Y → Type 2}
    (u : Gate (F:=fixedAt (Type 2)) e a n) (v : Gate (F:=fixedAt (Type 2)) e b m) :
    Gate (F:=fixedAt (Type 2)) e (fun Y i => a Y i → b Y i) (max n m+2) := by
  have h : Fed (I:=bundle (fixedAt (Type 2)) (fixedAt (Type 2)))
      (F:=fixedAt (Type 2)) (fun _ i => i.1 → i.2) 0 := primitive (b:=mapOf) (by simp [fixed])
  exact ((u.pair v).link h).grow (by omega)

abbrev Node := fixedAt Point.{2}

theorem Gate.probed {a b c : ∀ Y, I Y → Point.{2}} (u : Gate (F:=Node) e a n)
    (v : Gate (F:=Node) e b m) (w : Gate (F:=Node) e c k) :
    Gate (F:=Flag) e (fun Y i => observed (a Y i) (b Y i) (c Y i)) (max n (max m k)+3) := by
  have h : Fed (I:=bundle Node (bundle Node Node)) (F:=Flag)
      (fun _ i => observed i.1 i.2.1 i.2.2) 0 := primitive (b:=behavior) (by simp [fixed])
  exact ((u.pair (v.pair w)).link h).grow (by omega)

theorem Gate.linked {a b c : ∀ Y, I Y → Point.{2}} (u : Gate (F:=Node) e a n)
    (v : Gate (F:=Node) e b m) (w : Gate (F:=Node) e c k) :
    Gate (F:=Flag) e (fun Y i => appendable (a Y i) (b Y i) (c Y i)) (max n (max m k)+3) := by
  have h : Fed (I:=bundle Node (bundle Node Node)) (F:=Flag)
      (fun _ i => appendable i.1 i.2.1 i.2.2) 0 := primitive (b:=send) (by simp [fixed])
  exact ((u.pair (v.pair w)).link h).grow (by omega)
end
end Harmonics

/- HarmonicsParameters -/
namespace Harmonics
open Classical Etching
noncomputable section
universe u v
variable {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M}

/-- The five parameter maps can all be read from the present tuple. -/
structure Coordinates (e : Desk I) (s : ∀ M, I M → Frame M) : Prop where
  dig : Gate (F:=wires (fixedAt Nat) varying) e (fun M i => (s M i).dig) 12
  tag : Gate (F:=wires (fixedAt Type) varying) e (fun M i => (s M i).tag) 12
  elt : Gate (F:=wires (fixedAt Point.{0}) varying) e (fun M i => (s M i).elt) 12
  join : Gate (F:=wires varying (wires varying varying)) e (fun M i => (s M i).join) 12
  set : Gate (F:=wires (wires varying (fixedAt Prop)) varying) e (fun M i => (s M i).set) 12

theorem Coordinates.pack {d t u j b} {n₁ n₂ n₃ n₄ n₅}
    (hd : Gate (F:=wires (fixedAt Nat) varying) e d n₁)
    (ht : Gate (F:=wires (fixedAt Type) varying) e t n₂)
    (hu : Gate (F:=wires (fixedAt Point.{0}) varying) e u n₃)
    (hj : Gate (F:=wires varying (wires varying varying)) e j n₄)
    (hb : Gate (F:=wires (wires varying (fixedAt Prop)) varying) e b n₅)
    (l : n₁ ≤ 12 ∧ n₂ ≤ 12 ∧ n₃ ≤ 12 ∧ n₄ ≤ 12 ∧ n₅ ≤ 12) :
    Coordinates e (fun M i => ⟨d M i,t M i,u M i,j M i,b M i⟩) :=
  ⟨hd.grow l.1,ht.grow l.2.1,hu.grow l.2.2.1,hj.grow l.2.2.2.1,hb.grow l.2.2.2.2⟩

theorem Form.fix {F : Sorts.{v}} [Pass F] {n} (a : Form F n) (b : n ≤ 16) :
    Form F 16 := a.grow b
end
end Harmonics

/- HarmonicsClass -/
namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_narrow {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires varying (fixedAt Prop)) (fixedAt Prop))) e (fun M _ => @Etching.narrow M) 100 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.truth
    let h2 := e.with (Form.obj.map Form.truth)
    let h3 := h2.with Form.classOf
    let h4 := Form.member.map Form.obj
    let h5 := h3.with (Form.member.map Form.obj)
    let h6 := h5.with Form.obj
    let h11 := Form.obj.here h5
    let h13 := h6.with Form.member
    let h14 := Form.member.here h6
    let h26 := ((((h4.here h3).under Form.obj).under Form.member).ap h14).test (h11.under Form.member)
    let h27 := ((h14.fiber).test ((((Form.classOf.here h2).under h4).under Form.obj).under Form.member)).and h26
    let h29 := (((((h1.here e).under Form.classOf).under h4).under Form.obj).ap h11).iff (Form.member.some h27)
    exact (h1.abstract Form.truth (Form.classOf.some (h4.some (Form.obj.every h29))))
  decide

theorem Gate.l_grades {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt Nat) varying) (wires (wires (fixedAt Type) varying) (wires (wires (fixedAt Point.{0}) varying) (wires (wires varying (wires varying varying)) (wires (wires (wires varying (fixedAt Prop)) varying) (fixedAt Prop))))))) e (fun M _ => @Etching.grades M) 200 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.obj
    let h2 := e.with (Form.num.map Form.obj)
    let h3 := Form.fam.map Form.obj
    let h4 := h2.with (Form.fam.map Form.obj)
    let h5 := Form.element.map Form.obj
    let h6 := h4.with (Form.element.map Form.obj)
    let h8 := Form.obj.map (Form.obj.map Form.obj)
    let h9 := h6.with (Form.obj.map (Form.obj.map Form.obj))
    let h10 := Form.obj.map Form.truth
    let h11 := h10.map Form.obj
    let h12 := h9.with ((Form.obj.map Form.truth).map Form.obj)
    let h13 := Form.obj.map Form.num
    let h14 := h12.with (Form.obj.map Form.num)
    let h16 := h13.here h12
    let h25 := Form.num.here h14
    let h26 := (((((((h1.here e).under h3).under h5).under h8).under h11).under h13).under Form.num).ap h25
    let h30 := Form.num.every (((h16.under Form.num).ap h26).test (Gate.nat 0 (h14.with Form.num)))
    let h40 := ((((((h3.here h2).under h5).under h8).under h11).under h13).under Form.fam).ap (Form.fam.here h14)
    let h44 := Form.fam.every (((h16.under Form.fam).ap h40).test (Gate.nat 1 (h14.with Form.fam)))
    let h53 := (((((h5.here h4).under h8).under h11).under h13).under Form.element).ap (Form.element.here h14)
    let h56 := ((h16.under Form.element).ap h53).test (Gate.nat 2 (h14.with Form.element))
    let h58 := h14.with Form.obj
    let h68 := (Form.obj.here h14).under Form.obj
    let h70 := Form.obj.here h58
    let h71 := ((((((h8.here h6).under h11).under h13).under Form.obj).under Form.obj).ap h68).ap h70
    let h74 := (((h16.under Form.obj).under Form.obj).ap h71).test (Gate.nat 3 (h58.with Form.obj))
    let h77 := h14.with (Form.obj.map Form.truth)
    let h79 := h10.here h14
    let h88 := ((h16.under h10).ap ((((h11.here h9).under h13).under h10).ap h79)).test (Gate.nat 4 h77)
    let h91 := (Form.obj.every (Form.obj.every h74)).and (h10.every (((Gate.l_narrow h77).ap h79).imp h88))
    let h96 := h11.abstract Form.truth (h13.some (h30.and (h44.and ((Form.element.every h56).and h91))))
    let h97 := h11.map Form.truth
    let h99 := h8.map h97
    let h101 := h5.map h99
    exact (h1.abstract (h3.map h101) (h3.abstract h101 (h5.abstract h99 (h8.abstract h97 h96))))
  decide

theorem Gate.l_separated {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt Nat) varying) (wires (wires (fixedAt Type) varying) (wires (wires (fixedAt Point.{0}) varying) (wires (wires varying (wires varying varying)) (wires (wires (wires varying (fixedAt Prop)) varying) (fixedAt Prop))))))) e (fun M _ => @Etching.separated M) 300 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.obj
    let h2 := e.with (Form.num.map Form.obj)
    let h3 := Form.fam.map Form.obj
    let h4 := h2.with (Form.fam.map Form.obj)
    let h5 := Form.element.map Form.obj
    let h6 := h4.with (Form.element.map Form.obj)
    let h8 := Form.obj.map (Form.obj.map Form.obj)
    let h9 := h6.with (Form.obj.map (Form.obj.map Form.obj))
    let h10 := Form.obj.map Form.truth
    let h11 := h10.map Form.obj
    let h12 := h9.with ((Form.obj.map Form.truth).map Form.obj)
    let h13 := h12.with Form.num
    let h14 := h13.with Form.num
    let h19 := ((((h1.here e).under h3).under h5).under h8).under h11
    let h21 := (h19.under Form.num).under Form.num
    let h23 := (Form.num.here h12).under Form.num
    let h25 := Form.num.here h13
    let h32 := h12.with Form.fam
    let h33 := h32.with Form.fam
    let h39 := (((((h3.here h2).under h5).under h8).under h11).under Form.fam).under Form.fam
    let h41 := (Form.fam.here h12).under Form.fam
    let h43 := Form.fam.here h32
    let h50 := h12.with Form.element
    let h51 := h50.with Form.element
    let h56 := ((((h5.here h4).under h8).under h11).under Form.element).under Form.element
    let h58 := (Form.element.here h12).under Form.element
    let h60 := Form.element.here h50
    let h66 := Form.element.every (Form.element.every (((h56.ap h58).test (h56.ap h60)).imp (h58.test h60)))
    let h67 := h12.with Form.obj
    let h68 := h67.with Form.obj
    let h69 := h68.with Form.obj
    let h70 := h69.with Form.obj
    let h76 := (((((h8.here h6).under h11).under Form.obj).under Form.obj).under Form.obj).under Form.obj
    let h80 := (((Form.obj.here h12).under Form.obj).under Form.obj).under Form.obj
    let h84 := ((Form.obj.here h67).under Form.obj).under Form.obj
    let h87 := (Form.obj.here h68).under Form.obj
    let h89 := Form.obj.here h69
    let h95 := (((h76.ap h80).ap h84).test ((h76.ap h87).ap h89)).imp ((h80.test h87).and (h84.test h89))
    let h100 := h12.with (Form.obj.map Form.truth)
    let h102 := Gate.l_narrow (h100.with (Form.obj.map Form.truth))
    let h103 := h10.here h12
    let h104 := h103.under h10
    let h106 := h10.here h100
    let h109 := (h11.here h9).under h10
    let h110 := h109.under h10
    let h117 := (h102.ap h104).imp ((h102.ap h106).imp (((h110.ap h104).test (h110.ap h106)).imp (h104.test h106)))
    let h127 := (h109.ap h103).test ((h19.under h10).ap (Gate.nat 0 h100))
    let h130 := (h10.every (h10.every h117)).and (h10.every ((((Gate.l_narrow h100).ap h103).neg).imp h127))
    let h132 := h66.and ((Form.obj.every (Form.obj.every (Form.obj.every (Form.obj.every h95)))).and h130)
    let h133 := (Form.fam.every (Form.fam.every (((h39.ap h41).test (h39.ap h43)).imp (h41.test h43)))).and h132
    let h134 := (Form.num.every (Form.num.every (((h21.ap h23).test (h21.ap h25)).imp (h23.test h25)))).and h133
    let h136 := h11.map Form.truth
    let h138 := h8.map h136
    let h140 := h5.map h138
    let h141 := h3.abstract h140 (h5.abstract h138 (h8.abstract h136 (h11.abstract Form.truth h134)))
    exact (h1.abstract (h3.map h140) h141)
  decide

theorem Gate.l_generated {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt Nat) varying) (wires (wires (fixedAt Type) varying) (wires (wires (fixedAt Point.{0}) varying) (wires (wires varying (wires varying varying)) (wires (wires (wires varying (fixedAt Prop)) varying) (fixedAt Prop))))))) e (fun M _ => @Etching.generated M) 400 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.obj
    let h2 := e.with (Form.num.map Form.obj)
    let h3 := Form.fam.map Form.obj
    let h4 := h2.with (Form.fam.map Form.obj)
    let h5 := Form.element.map Form.obj
    let h6 := h4.with (Form.element.map Form.obj)
    let h8 := Form.obj.map (Form.obj.map Form.obj)
    let h9 := h6.with (Form.obj.map (Form.obj.map Form.obj))
    let h10 := Form.obj.map Form.truth
    let h11 := h10.map Form.obj
    let h12 := h9.with ((Form.obj.map Form.truth).map Form.obj)
    let h13 := h12.with (Form.obj.map Form.truth)
    let h14 := h13.with Form.num
    let h15 := h10.here h12
    let h24 := Form.num.here h13
    let h25 := (((((((h1.here e).under h3).under h5).under h8).under h11).under h10).under Form.num).ap h24
    let h28 := h13.with Form.fam
    let h37 := ((((((h3.here h2).under h5).under h8).under h11).under h10).under Form.fam).ap (Form.fam.here h13)
    let h40 := h13.with Form.element
    let h48 := (((((h5.here h4).under h8).under h11).under h10).under Form.element).ap (Form.element.here h13)
    let h51 := h13.with Form.obj
    let h52 := h51.with Form.obj
    let h53 := h15.under Form.obj
    let h54 := h53.under Form.obj
    let h55 := Form.obj.here h13
    let h56 := h55.under Form.obj
    let h58 := Form.obj.here h51
    let h67 := h54.ap (((((((h8.here h6).under h11).under h10).under Form.obj).under Form.obj).ap h56).ap h58)
    let h72 := h13.with (Form.obj.map Form.truth)
    let h74 := h10.here h13
    let h76 := h72.with Form.obj
    let h78 := Form.obj.here h72
    let h80 := h15.under h10
    let h89 := h80.ap ((((h11.here h9).under h10).under h10).ap h74)
    let h90 := (Form.obj.every (((h74.under Form.obj).ap h78).imp ((h80.under Form.obj).ap h78))).imp h89
    let h95 := (h10.every (((Gate.l_narrow h72).ap h74).imp h90)).imp (Form.obj.every (h53.ap h55))
    let h96 := (Form.obj.every (Form.obj.every ((h54.ap h56).imp ((h54.ap h58).imp h67)))).imp h95
    let h97 := (Form.element.every ((h15.under Form.element).ap h48)).imp h96
    let h98 := (Form.fam.every ((h15.under Form.fam).ap h37)).imp h97
    let h101 := h11.abstract Form.truth (h10.every ((Form.num.every ((h15.under Form.num).ap h25)).imp h98))
    let h102 := h11.map Form.truth
    let h104 := h8.map h102
    let h106 := h5.map h104
    exact (h1.abstract (h3.map h106) (h3.abstract h106 (h5.abstract h104 (h8.abstract h102 h101))))
  decide
end
end Harmonics

/- HarmonicsArithmetic -/
namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_add {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt Nat) (wires (fixedAt Nat) (fixedAt Nat)))) e (fun _ _ => Nat.add) 100 := by
  apply Gate.grow
  · let h2 := Form.num.map (Form.num.map Form.num)
    let h3 := e.with (Form.num.map (Form.num.map Form.num))
    let h4 := h3.with Form.num
    let h6 := (h2.here e).under Form.num
    let h7 := Form.num.here h3
    let h13 := h4.with Form.num
    let h16 := (h6.under Form.num).ap (h7.under Form.num)
    let h17 := Form.num.here h4
    let h24 := Form.num.every (Form.num.every ((h16.ap (h17.succ)).test ((h16.ap h17).succ)))
    refine h2.solve ((Form.num.every (((h6.ap h7).ap (Gate.nat 0 h4)).test h7)).and h24) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext x y
      induction y with
      | zero => rw [a]; rfl
      | succ k ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_mul {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt Nat) (wires (fixedAt Nat) (fixedAt Nat)))) e (fun _ _ => Nat.mul) 200 := by
  apply Gate.grow
  · let h2 := Form.num.map (Form.num.map Form.num)
    let h3 := e.with (Form.num.map (Form.num.map Form.num))
    let h4 := h3.with Form.num
    let h6 := (h2.here e).under Form.num
    let h7 := Form.num.here h3
    let h9 := Gate.nat 0 h4
    let h15 := h7.under Form.num
    let h16 := (h6.under Form.num).ap h15
    let h17 := Form.num.here h4
    let h24 := (h16.ap (h17.succ)).test (((Gate.l_add (h4.with Form.num)).ap (h16.ap h17)).ap h15)
    let h27 := (Form.num.every (((h6.ap h7).ap h9).test h9)).and (Form.num.every (Form.num.every h24))
    refine h2.solve h27 ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext x y
      induction y with
      | zero => rw [a]; rfl
      | succ k ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_pow {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt Nat) (wires (fixedAt Nat) (fixedAt Nat)))) e (fun _ _ => Nat.pow) 300 := by
  apply Gate.grow
  · let h2 := Form.num.map (Form.num.map Form.num)
    let h3 := e.with (Form.num.map (Form.num.map Form.num))
    let h4 := h3.with Form.num
    let h6 := (h2.here e).under Form.num
    let h7 := Form.num.here h3
    let h16 := h7.under Form.num
    let h17 := (h6.under Form.num).ap h16
    let h18 := Form.num.here h4
    let h25 := (h17.ap (h18.succ)).test (((Gate.l_mul (h4.with Form.num)).ap (h17.ap h18)).ap h16)
    let h27 := Form.num.every (Form.num.every h25)
    refine h2.solve ((Form.num.every (((h6.ap h7).ap (Gate.nat 0 h4)).test (Gate.nat 1 h4))).and h27) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext x y
      induction y with
      | zero => rw [a]; rfl
      | succ k ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_lt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt Nat) (wires (fixedAt Nat) (fixedAt Prop)))) e (fun _ _ => Nat.lt) 160 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h8 := (Gate.l_add (h2.with Form.num)).ap (((Form.num.here e).under Form.num).under Form.num)
    let h15 := Form.num.some ((h8.ap ((Form.num.here h2).succ)).test ((Form.num.here h1).under Form.num))
    refine (Form.num.abstract (Form.num.map Form.truth) (Form.num.abstract Form.truth h15)).congr ?_
    intro M i
    funext a b
    apply propext
    change Nat at a b
    change (∃ k : Nat, a + (k+1) = b) ↔ a < b
    constructor
    · rintro ⟨k,w⟩
      omega
    intro h
    exact ⟨b-(a+1),by omega⟩
  decide
end
end Harmonics

/- HarmonicsPick -/
namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_singleOr {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) :
    Gate (F:=(wires F (wires (wires F (fixedAt Prop)) F))) e (fun M _ => @Frame.singleOr (F M)) 180 := by
  apply Gate.grow
  · let h1 := zF.map Form.truth
    let h3 := zF.map (h1.map zF)
    let h4 := e.with (zF.map ((zF.map Form.truth).map zF))
    let h5 := h4.with zF
    let h6 := h5.with (zF.map Form.truth)
    let h7 := h6.with zF
    let h8 := h1.here h5
    let h9 := h8.under zF
    let h10 := zF.here h6
    let h12 := h7.with zF
    let h14 := zF.here h7
    let h20 := (h9.ap h10).and (zF.every (((h9.under zF).ap h14).imp ((h10.under zF).test h14)))
    let h23 := ((h3.here e).under zF).under h1
    let h26 := (zF.here h4).under h1
    let h38 := ((zF.some h20).neg).imp (((h23.ap h26).ap h8).test h26)
    let h40 := h1.every ((zF.every (h20.imp ((((h23.under zF).ap (h26.under zF)).ap h9).test h10))).and h38)
    refine h3.solve (zF.every h40) ?_
    intro M i f
    dsimp only
    constructor
    · intro h
      funext z P
      rw [Frame.singleOr]
      split
      · rename_i p
        exact ((h z P).1 _ (choose_spec p)).symm
      rename_i p
      exact ((h z P).2 p).symm
    rintro rfl z P
    constructor
    · rintro x ⟨a,t⟩
      have w : ∃ x, P x ∧ ∀ y, P y → x = y := ⟨x,a,t⟩
      rw [Frame.singleOr,dite_eq_left w]
      exact (choose_spec w).2 _ a
    intro h
    rw [Frame.singleOr,dite_eq_right h]
  decide

theorem Gate.l_select {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying (fixedAt Prop)) varying)) e (fun M i => @Etching.Frame.select M (s M i)) 320 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.truth
    let h2 := e.with (Form.obj.map Form.truth)
    let h9 := (Gate.l_singleOr h2 (Form.obj.fix (by decide))).ap (((z.dig).under h1).ap (Gate.nat 0 h2))
    exact (h1.abstract Form.obj (h9.ap (h1.here e)))
  decide

theorem Gate.l_count {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying (fixedAt Nat))) e (fun M i => @Etching.Frame.count M (s M i)) 405 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h6 := h1.with Form.num
    let h13 := (Form.obj.here e).under Form.num
    let h14 := ((((z.dig).under Form.obj).under Form.num).ap (Form.num.here h1)).test h13
    let h15 := Form.num.abstract Form.truth h14
    let h16 := ((Gate.l_singleOr h1 (Form.num.fix (by decide))).ap (Gate.nat 0 h1)).ap h15
    exact (Form.obj.abstract Form.num h16)
  decide

theorem Gate.l_contains {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying (wires varying (fixedAt Prop)))) e (fun M i => @Etching.Frame.contains M (s M i)) 490 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h2 := h1.with Form.obj
    let h3 := Form.obj.map Form.truth
    let h6 := h3.here h2
    let h15 := ((((z.set).under Form.obj).under Form.obj).under h3).ap h6
    let h19 := h6.ap ((Form.obj.here h1).under h3)
    let h20 := ((((Form.obj.here e).under Form.obj).under h3).test h15).and h19
    let h22 := h3.some (((Gate.l_narrow (h2.with (Form.obj.map Form.truth))).ap h6).and h20)
    exact (Form.obj.abstract h3 (Form.obj.abstract Form.truth h22))
  decide

theorem Gate.l_fst {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying varying)) e (fun M i => @Etching.Frame.fst M (s M i)) 575 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h4 := h1.with Form.obj
    let h5 := h4.with Form.obj
    let h14 := (Form.obj.here h1).under Form.obj
    let h17 := (((((z.join).under Form.obj).under Form.obj).under Form.obj).ap h14).ap (Form.obj.here h4)
    let h19 := Form.obj.some ((((Form.obj.here e).under Form.obj).under Form.obj).test h17)
    let h21 := ((Gate.l_select z).under Form.obj).ap (Form.obj.abstract Form.truth h19)
    exact (Form.obj.abstract Form.obj h21)
  decide

theorem Gate.l_snd {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying varying)) e (fun M i => @Etching.Frame.snd M (s M i)) 660 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h4 := h1.with Form.obj
    let h5 := h4.with Form.obj
    let h16 := (Form.obj.here h1).under Form.obj
    let h17 := (((((z.join).under Form.obj).under Form.obj).under Form.obj).ap (Form.obj.here h4)).ap h16
    let h19 := Form.obj.some ((((Form.obj.here e).under Form.obj).under Form.obj).test h17)
    let h21 := ((Gate.l_select z).under Form.obj).ap (Form.obj.abstract Form.truth h19)
    exact (Form.obj.abstract Form.obj h21)
  decide

theorem Gate.l_read {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying (wires varying varying))) e (fun M i => @Etching.Frame.read M (s M i)) 745 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h2 := h1.with Form.obj
    let h6 := h2.with Form.obj
    let h13 := ((Form.obj.here e).under Form.obj).under Form.obj
    let h20 := (Form.obj.here h1).under Form.obj
    let h23 := (((((z.join).under Form.obj).under Form.obj).under Form.obj).ap h20).ap (Form.obj.here h2)
    let h24 := (((((Gate.l_contains z).under Form.obj).under Form.obj).under Form.obj).ap h13).ap h23
    let h26 := (((Gate.l_select z).under Form.obj).under Form.obj).ap (Form.obj.abstract Form.truth h24)
    exact (Form.obj.abstract (Form.obj.map Form.obj) (Form.obj.abstract Form.obj h26))
  decide

theorem Gate.l_bundle {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying varying)) e (fun M i => @Etching.Frame.bundle M (s M i)) 830 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h4 := h1.with Form.obj
    let h5 := h4.with Form.element
    let h10 := Form.element.here h4
    let h15 := ((Form.obj.here e).under Form.obj).under Form.element
    let h23 := (Form.obj.here h1).under Form.element
    let h24 := (((((z.elt).under Form.obj).under Form.obj).under Form.element).ap h10).test h23
    let h25 := ((((((z.tag).under Form.obj).under Form.obj).under Form.element).ap (h10.base)).test h15).and h24
    let h28 := ((z.set).under Form.obj).ap (Form.obj.abstract Form.truth (Form.element.some h25))
    exact (Form.obj.abstract Form.obj h28)
  decide

theorem Gate.l_nats {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=varying) e (fun M i => @Etching.Frame.nats M (s M i)) 915 := by
  apply Gate.grow
  · let h2 := e.with Form.obj
    let h3 := h2.with Form.num
    let h10 := (Form.obj.here e).under Form.num
    let h12 := Form.num.some (((((z.dig).under Form.obj).under Form.num).ap (Form.num.here h2)).test h10)
    exact ((z.set).ap (Form.obj.abstract Form.truth h12))
  decide

theorem Gate.l_small {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=varying) e (fun M i => @Etching.Frame.small M (s M i)) 1000 := by
  apply Gate.grow
  · let h2 := e.with Form.obj
    let h3 := h2.with Form.fam
    let h10 := (Form.obj.here e).under Form.fam
    let h12 := Form.fam.some (((((z.tag).under Form.obj).under Form.fam).ap (Form.fam.here h2)).test h10)
    exact ((z.set).ap (Form.obj.abstract Form.truth h12))
  decide
end
end Harmonics

/- HarmonicsSequence -/
namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_tail {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) :
    Gate (F:=(wires (buses F) (buses F))) e (fun M _ => @List.tail (F M)) 210 := by
  apply Gate.grow
  · let h1 := zF.list
    let h2 := h1.map h1
    let h3 := e.with ((zF.list).map (zF.list))
    let h4 := h2.here e
    let h5 := Gate.nil zF h3
    let h8 := h3.with zF
    let h9 := h8.with (zF.list)
    let h14 := h1.here h8
    let h19 := zF.every (h1.every ((((h4.under zF).under h1).ap (((zF.here h3).under h1).cons h14)).test h14))
    refine h2.solve (((h4.ap h5).test h5).and h19) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext l
      cases l with
      | nil => exact a.symm
      | cons x l => exact (b x l).symm
    rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_append {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) :
    Gate (F:=(wires (buses F) (wires (buses F) (buses F)))) e (fun M _ => @List.append (F M)) 210 := by
  apply Gate.grow
  · let h1 := zF.list
    let h3 := h1.map (h1.map h1)
    let h4 := e.with ((zF.list).map ((zF.list).map (zF.list)))
    let h6 := h3.here e
    let h10 := h1.here h4
    let h14 := h4.with zF
    let h15 := h14.with (zF.list)
    let h16 := h15.with (zF.list)
    let h19 := ((h6.under zF).under h1).under h1
    let h22 := ((zF.here h4).under h1).under h1
    let h24 := (h1.here h14).under h1
    let h27 := h1.here h15
    let h35 := zF.every (h1.every (h1.every (((h19.ap (h22.cons h24)).ap h27).test (h22.cons ((h19.ap h24).ap h27)))))
    let h36 := (h1.every ((((h6.under h1).ap (Gate.nil zF (h4.with (zF.list)))).ap h10).test h10)).and h35
    refine h3.solve h36 ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext l r
      induction l with
      | nil => rw [a];rfl
      | cons x l ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  decide

theorem Gate.l_map {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) {G : Type 2 → Type w} [Pass G] (zG : Form G 16) :
    Gate (F:=(wires (wires F G) (wires (buses F) (buses G)))) e (fun M _ => @List.map (F M) (G M)) 210 := by
  apply Gate.grow
  · let h1 := zF.map zG
    let h2 := zF.list
    let h5 := h1.map (h2.map (zG.list))
    let h6 := e.with ((zF.map zG).map ((zF.list).map (zG.list)))
    let h7 := h6.with (zF.map zG)
    let h9 := (h5.here e).under h1
    let h10 := h1.here h6
    let h17 := h7.with zF
    let h18 := h17.with (zF.list)
    let h22 := (h10.under zF).under h2
    let h23 := ((h9.under zF).under h2).ap h22
    let h25 := (zF.here h7).under h2
    let h26 := h2.here h17
    let h35 := h1.every (zF.every (h2.every ((h23.ap (h25.cons h26)).test ((h22.ap h25).cons (h23.ap h26)))))
    refine h5.solve ((h1.every (((h9.ap h10).ap (Gate.nil zF h7)).test (Gate.nil zG h7))).and h35) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g l
      induction l with
      | nil => rw [a];rfl
      | cons x l ih => rw [b,← ih];rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  decide

theorem Gate.l_flatMap {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) {G : Type 2 → Type w} [Pass G] (zG : Form G 16) :
    Gate (F:=(wires (wires F (buses G)) (wires (buses F) (buses G)))) e (fun M _ => @List.flatMap (F M) (G M)) 416 := by
  apply Gate.grow
  · let h1 := zG.list
    let h2 := zF.map h1
    let h3 := zF.list
    let h5 := h2.map (h3.map h1)
    let h6 := e.with ((zF.map (zG.list)).map ((zF.list).map (zG.list)))
    let h7 := h6.with (zF.map (zG.list))
    let h9 := (h5.here e).under h2
    let h10 := h2.here h6
    let h17 := h7.with zF
    let h22 := (h10.under zF).under h3
    let h23 := ((h9.under zF).under h3).ap h22
    let h25 := (zF.here h7).under h3
    let h26 := h3.here h17
    let h34 := ((Gate.l_append (h17.with (zF.list)) (zG.fix (by decide))).ap (h22.ap h25)).ap (h23.ap h26)
    let h38 := h2.every (zF.every (h3.every ((h23.ap (h25.cons h26)).test h34)))
    refine h5.solve ((h2.every (((h9.ap h10).ap (Gate.nil zF h7)).test (Gate.nil zG h7))).and h38) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g l
      induction l with
      | nil => rw [a];rfl
      | cons x l ih => rw [b,← ih];rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  decide
end
end Harmonics

/- HarmonicsWires -/
namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_start {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(buses (wires varying varying))) e (fun M i => @Etching.Frame.start M (s M i)) 1170 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h2 := Form.obj.here e
    let h7 := (z.dig).under Form.obj
    let h15 := h7.ap (((Gate.l_add h1).ap (((Gate.l_count z).under Form.obj).ap h2)).ap (Gate.nat 1 h1))
    let h28 := Gate.nil (Form.obj.map Form.obj) e
    let h29 := (Form.obj.abstract Form.obj ((Gate.l_small z).under Form.obj)).cons h28
    let h30 := (Form.obj.abstract Form.obj ((Gate.l_nats z).under Form.obj)).cons h29
    let h32 := (Gate.l_bundle z).cons ((Form.obj.abstract Form.obj (h7.ap (Gate.nat 0 h1))).cons h30)
    let h35 := (Gate.l_fst z).cons ((Gate.l_snd z).cons ((Form.obj.abstract Form.obj h15).cons h32))
    exact ((Form.obj.abstract Form.obj h2).cons h35)
  decide

theorem Gate.l_off {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires varying varying))) e (fun M i => @Etching.Frame.off M (s M i)) 1235 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with Form.obj
    let h10 := ((z.dig).under h1).under Form.obj
    let h12 := h10.ap (Gate.nat 1 h3)
    let h16 := h10.ap (Gate.nat 0 h3)
    let h17 := (((((h1.here e).under Form.obj).ap (Form.obj.here h2)).test h12).neg).ite h12 h16
    exact (h1.abstract h1 (Form.obj.abstract Form.obj h17))
  decide

theorem Gate.l_gather {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires varying varying))) e (fun M i => @Etching.Frame.gather M (s M i)) 1300 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with Form.obj
    let h17 := ((((z.join).under h1).under Form.obj).under Form.obj).ap ((Form.obj.here h2).under Form.obj)
    let h26 := ((((z.dig).under h1).under Form.obj).under Form.obj).ap (Gate.nat 1 (h3.with Form.obj))
    let h27 := ((((h1.here e).under Form.obj).under Form.obj).ap (h17.ap (Form.obj.here h3))).test h26
    let h29 := (((z.set).under h1).under Form.obj).ap (Form.obj.abstract Form.truth h27)
    exact (h1.abstract h1 (Form.obj.abstract Form.obj h29))
  decide

theorem Gate.l_unit {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires varying varying))) e (fun M i => @Etching.Frame.unit M (s M i)) 1365 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with Form.obj
    let h13 := ((h1.here e).under Form.obj).ap (Form.obj.here h2)
    let h14 := (((Gate.l_contains z).under h1).under Form.obj).ap h13
    let h16 := Form.obj.abstract Form.obj ((((Gate.l_select z).under h1).under Form.obj).ap h14)
    exact (h1.abstract h1 h16)
  decide

theorem Gate.l_bond {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.bond M (s M i)) 1430 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h12 := Form.obj.here h3
    let h14 := ((((z.join).under h1).under h1).under Form.obj).ap ((((h1.here e).under h1).under Form.obj).ap h12)
    let h20 := h1.abstract h1 (Form.obj.abstract Form.obj (h14.ap (((h1.here h2).under Form.obj).ap h12)))
    exact (h1.abstract (h1.map h1) h20)
  decide

theorem Gate.l_ramify {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.ramify M (s M i)) 1495 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h9 := h4.with Form.obj
    let h10 := h9.with Form.obj
    let h16 := (((((Gate.l_contains z).under h1).under h1).under Form.obj).under Form.obj).under Form.obj
    let h24 := ((Form.obj.here h3).under Form.obj).under Form.obj
    let h26 := h16.ap ((((((h1.here e).under h1).under Form.obj).under Form.obj).under Form.obj).ap h24)
    let h27 := Form.obj.here h9
    let h34 := (((((z.join).under h1).under h1).under Form.obj).under Form.obj).under Form.obj
    let h42 := ((((h1.here h2).under Form.obj).under Form.obj).under Form.obj).ap ((h34.ap h24).ap h27)
    let h48 := Form.obj.some ((h26.ap h27).and (((h34.ap h27).ap h42).test ((Form.obj.here h4).under Form.obj)))
    let h50 := ((((z.set).under h1).under h1).under Form.obj).ap (Form.obj.abstract Form.truth h48)
    exact (h1.abstract (h1.map h1) (h1.abstract h1 (Form.obj.abstract Form.obj h50)))
  decide

theorem Gate.l_sameAt {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.sameAt M (s M i)) 1560 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h8 := Form.obj.here h3
    let h13 := ((((h1.here e).under h1).under Form.obj).ap h8).test (((h1.here h2).under Form.obj).ap h8)
    let h17 := (((z.dig).under h1).under h1).under Form.obj
    let h23 := Form.obj.abstract Form.obj (h13.ite (h17.ap (Gate.nat 1 h4)) (h17.ap (Gate.nat 0 h4)))
    exact (h1.abstract (h1.map h1) (h1.abstract h1 h23))
  decide

theorem Gate.l_inAt {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.inAt M (s M i)) 1625 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h12 := Form.obj.here h3
    let h13 := (((h1.here e).under h1).under Form.obj).ap h12
    let h17 := ((h1.here h2).under Form.obj).ap h12
    let h22 := (((z.dig).under h1).under h1).under Form.obj
    let h24 := h22.ap (Gate.nat 1 h4)
    let h26 := h22.ap (Gate.nat 0 h4)
    let h27 := ((((((Gate.l_contains z).under h1).under h1).under Form.obj).ap h13).ap h17).ite h24 h26
    exact (h1.abstract (h1.map h1) (h1.abstract h1 (Form.obj.abstract Form.obj h27)))
  decide

theorem Gate.l_access {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.access M (s M i)) 1690 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h12 := Form.obj.here h3
    let h13 := (((h1.here e).under h1).under Form.obj).ap h12
    let h17 := ((h1.here h2).under Form.obj).ap h12
    let h18 := (((((Gate.l_read z).under h1).under h1).under Form.obj).ap h13).ap h17
    exact (h1.abstract (h1.map h1) (h1.abstract h1 (Form.obj.abstract Form.obj h18)))
  decide

theorem Gate.l_single {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(buses (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.single M (s M i)) 1755 := by
  apply Gate.grow
  · let h4 := Form.obj.map Form.obj
    let h8 := (Gate.l_gather z).cons ((Gate.l_unit z).cons (Gate.nil (h4.map h4) e))
    exact ((Gate.l_off z).cons h8)
  decide

theorem Gate.l_double {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(buses (wires (wires varying varying) (wires (wires varying varying) (wires varying varying))))) e (fun M i => @Etching.Frame.double M (s M i)) 1820 := by
  apply Gate.grow
  · let h2 := Form.obj.map Form.obj
    let h3 := e.with (Form.obj.map Form.obj)
    let h4 := h3.with (Form.obj.map Form.obj)
    let h5 := h4.with Form.obj
    let h13 := (((h2.here e).under h2).under Form.obj).ap (((h2.here h3).under Form.obj).ap (Form.obj.here h4))
    let h16 := h2.map h2
    let h25 := (Gate.l_inAt z).cons ((Gate.l_access z).cons (Gate.nil (h2.map h16) e))
    let h27 := (Gate.l_ramify z).cons ((Gate.l_sameAt z).cons h25)
    let h28 := (h2.abstract h16 (h2.abstract h2 (Form.obj.abstract Form.obj h13))).cons h27
    exact ((Gate.l_bond z).cons h28)
  decide
end
end Harmonics

/- HarmonicsClock -/
namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_volume {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (buses (wires varying varying)) (fixedAt Nat))) e (fun M i => @Etching.Frame.volume M (s M i)) 1800 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := h1.list
    let h3 := h2.map Form.num
    let h4 := e.with (((Form.obj.map Form.obj).list).map Form.num)
    let h5 := h3.here e
    let h10 := h4.with (Form.obj.map Form.obj)
    let h11 := h10.with ((Form.obj.map Form.obj).list)
    let h13 := (h5.under h1).under h2
    let h15 := (h1.here h4).under h2
    let h16 := h2.here h10
    let h36 := h15.ap (((((z.dig).under h3).under h1).under h2).ap (Gate.nat 0 h11))
    let h37 := ((((Gate.l_count z).under h3).under h1).under h2).ap h36
    let h43 := h13.ap ((Gate.l_tail h11 (h1.fix (by decide))).ap h16)
    let h44 := ((Gate.l_mul h11).ap (((Gate.l_pow h11).ap (Gate.nat 2 h11)).ap h37)).ap h43
    let h48 := h1.every (h2.every ((h13.ap (h15.cons h16)).test (((Gate.l_add h11).ap (h13.ap h16)).ap h44)))
    refine h3.solve (((h5.ap (Gate.nil h1 h4)).test (Gate.nat 1 h4)).and h48) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext l
      induction l using Frame.volume.induct with
      | case1 => rw [Frame.volume.eq_1]; exact a.symm
      | case2 x l ih j => rw [Frame.volume.eq_2,b,ih,j];rfl
    rintro rfl
    exact ⟨Frame.volume.eq_1 _,Frame.volume.eq_2 _⟩
  decide

theorem Gate.l_grow {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (buses (wires varying varying)) (buses (wires varying varying)))) e (fun M i => @Etching.Frame.grow M (s M i)) 2300 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := h1.list
    let h3 := e.with ((Form.obj.map Form.obj).list)
    let h4 := h1.fix (by decide)
    let h5 := Gate.l_append h3 h4
    let h6 := h3.with Form.obj
    let h13 := h2.here e
    let h15 := (((Gate.l_volume z).under h2).under Form.obj).ap (h13.under Form.obj)
    let h19 := h5.ap ((Form.obj.abstract Form.obj ((((z.dig).under h2).under Form.obj).ap h15)).cons h13)
    let h20 := h1.map h1
    let h26 := (Gate.l_map (h3.with ((Form.obj.map Form.obj).map (Form.obj.map Form.obj))) h4 h4).ap (h20.here h3)
    let h32 := (Gate.l_single z).under h2
    let h33 := ((Gate.l_flatMap h3 (h20.fix (by decide)) h4).ap (h20.abstract h2 (h26.ap (h13.under h20)))).ap h32
    let h36 := h1.map h20
    let h39 := h3.with ((Form.obj.map Form.obj).map ((Form.obj.map Form.obj).map (Form.obj.map Form.obj)))
    let h47 := (Gate.l_map (h39.with (Form.obj.map Form.obj)) h4 h4).ap (((h36.here h3).under h1).ap (h1.here h39))
    let h48 := h13.under h36
    let h54 := h36.abstract h2 (((Gate.l_flatMap h39 h4 h4).ap (h1.abstract h2 (h47.ap (h48.under h1)))).ap h48)
    let h58 := ((Gate.l_flatMap h3 (h36.fix (by decide)) h4).ap h54).ap ((Gate.l_double z).under h2)
    exact (h2.abstract h2 ((h5.ap (h19.ap h33)).ap h58))
  decide

theorem Gate.l_epoch {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (fixedAt Nat) (buses (wires varying varying)))) e (fun M i => @Etching.Frame.epoch M (s M i)) 2450 := by
  apply Gate.grow
  · let h3 := Form.num.map ((Form.obj.map Form.obj).list)
    let h4 := e.with (Form.num.map ((Form.obj.map Form.obj).list))
    let h5 := h3.here e
    let h11 := h4.with Form.num
    let h12 := h5.under Form.num
    let h13 := Form.num.here h4
    let h21 := (h12.ap (h13.succ)).test ((((Gate.l_grow z).under h3).under Form.num).ap (h12.ap h13))
    let h23 := ((h5.ap (Gate.nat 0 h4)).test ((Gate.l_start z).under h3)).and (Form.num.every h21)
    refine h3.solve h23 ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext n
      induction n with
      | zero => exact a.symm
      | succ n ih => rw [Frame.epoch.eq_2,b,ih]
    rintro rfl
    exact ⟨Frame.epoch.eq_1 _,Frame.epoch.eq_2 _⟩
  decide

theorem Gate.l_tick {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (fixedAt Nat) (fixedAt Nat))) e (fun M i => @Etching.Frame.tick M (s M i)) 2600 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with (Form.num.map Form.num)
    let h3 := h1.here e
    let h4 := Gate.nat 0 h2
    let h7 := h2.with Form.num
    let h8 := h3.under Form.num
    let h9 := Form.num.here h2
    let h19 := (((Gate.l_epoch z).under h1).under Form.num).ap (h8.ap h9)
    let h22 := Form.num.every ((h8.ap (h9.succ)).test ((((Gate.l_volume z).under h1).under Form.num).ap h19))
    refine h1.solve (((h3.ap h4).test h4).and h22) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext n
      induction n with
      | zero => exact a.symm
      | succ n ih => rw [Frame.tick.eq_2,b,ih]
    rintro rfl
    exact ⟨Frame.tick.eq_1 _,Frame.tick.eq_2 _⟩
  decide
end
end Harmonics

/- HarmonicsTrace -/
namespace Harmonics
open Classical Etching
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

def traceOf (M : Type 2) (p : Nat → Nat) :=
  ∃ (d : Nat → M) (t : Type → M) (u : Point.{0} → M)
    (j : M → M → M) (b : (M → Prop) → M),
    grades d t u j b ∧ separated d t u j b ∧ generated d t u j b ∧
    Frame.tick ⟨d,t,u,j,b⟩ = p

theorem traceExactly (p) : (∃ M, traceOf M p) ↔ Kinetic.pulse = p := by
  constructor
  · rintro ⟨M,d,t,u,j,b,h,s,g,rfl⟩
    have h' : Fits ⟨d,t,u,j,b⟩ := ⟨h,s,g⟩
    exact funext h'.sameTick
  rintro rfl
  exact ⟨_,canonical.dig,canonical.tag,canonical.elt,canonical.join,canonical.set,
    canonicalGrades,canonicalSeparation,canonicalGenerated,(funext canonicalFits.sameTick).symm⟩

theorem Gate.l_traceOf {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) Flag)) e (fun M _ => @traceOf M) 2800 := by
  apply Gate.grow
  · let h1 := e.with (Form.num.map Form.num)
    let h2 := Form.num.map Form.obj
    let h3 := h1.with (Form.num.map Form.obj)
    let h4 := Form.fam.map Form.obj
    let h5 := h3.with (Form.fam.map Form.obj)
    let h6 := Form.element.map Form.obj
    let h7 := h5.with (Form.element.map Form.obj)
    let h9 := Form.obj.map (Form.obj.map Form.obj)
    let h10 := h7.with (Form.obj.map (Form.obj.map Form.obj))
    let h12 := (Form.obj.map Form.truth).map Form.obj
    let h13 := h10.with ((Form.obj.map Form.truth).map Form.obj)
    let h19 := ((((h2.here h1).under h4).under h6).under h9).under h12
    let h24 := (((h4.here h3).under h6).under h9).under h12
    let h28 := ((h6.here h5).under h9).under h12
    let h31 := (h9.here h7).under h12
    let h33 := h12.here h10
    let h54 := ((((((Form.num.map Form.num).here e).under h2).under h4).under h6).under h9).under h12
    let h55 := (Gate.l_tick (Coordinates.pack h19 h24 h28 h31 h33 (by decide))).test h54
    let h56 := ((((((Gate.l_generated h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h55
    let h57 := ((((((Gate.l_separated h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h56
    let h60 := h9.some (h12.some (((((((Gate.l_grades h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h57))
    exact ((Form.num.map Form.num).abstract Form.truth (h2.some (h4.some (h6.some h60))))
  decide
end
end Harmonics

/- FlatTags -/
namespace FlatTables
open Classical Census Harmonics
noncomputable section

abbrev Tag := List Nat

abbrev Letter := Tag × Point.{2}

abbrev Row := List Letter

abbrev Field := Type 2 → Tape → Row → Prop

def many (a : Tag) := 7 :: a

def hom (a b : Tag) := 8 :: a.length :: (a ++ b)

def tag : Axis → Tag
  | .point => [0]
  | .number => [1]
  | .truth => [2]
  | .family => [3]
  | .element => [4]
  | .classOf => [5]
  | .member => [6]
  | .series a => many (tag a)
  | .arrow a b => hom (tag a) (tag b)

theorem homInj {a b c d} (h : hom a b = hom c d) : a = c ∧ b = d := by
  obtain ⟨e,q⟩ := (List.cons.inj (List.cons.inj h).2)
  have u := congrArg (List.take a.length) q
  have v := congrArg (List.drop a.length) q
  have l : a = c := by simpa only [List.take_left,e,List.take_left'] using u
  subst c
  exact ⟨rfl,List.append_cancel_left q⟩

theorem tagInj {a b} (h : tag a = tag b) : a = b := by
  induction a generalizing b <;> cases b <;> simp [tag,many,hom] at h <;> try rfl
  · rename_i i j u v k l
    obtain ⟨p,q⟩ := homInj (a:=tag i) (b:=tag j) (c:=tag k) (d:=tag l)
      (by simp [hom,h.1,h.2])
    rw [u p,v q]
  · rename_i i u j
    rw [u h]

def letter {M} (v : Coord M) : Letter := (tag v.1,embedTwo v.2)

def line {M} (l : List (Coord M)) : Row := l.map letter

theorem letterInj {M} {x y : Coord M} (h : letter x = letter y) : x = y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨a,b⟩ := Prod.mk.inj h
  have t : i = j := tagInj a
  subst j
  have : x = y := eq_of_heq (Sigma.mk.inj b).2
  rw [this]

theorem lineInj {M} {s t : List (Coord M)} (h : line s = line t) : s = t := by
  induction s generalizing t <;> cases t
  · rfl
  · contradiction
  · contradiction
  · rename_i x s ih y t
    have u := List.cons.inj h
    rw [letterInj u.1,ih u.2]
end
end FlatTables

/- FlatWorld -/
namespace FlatTables
open Classical Census Harmonics
noncomputable section

/-- The permitted pairs of tag and space form the least closed family. -/
def closed (M : Type 2) (Q : Tag → Type 2 → Prop) :=
  Q [0] M ∧ Q [1] (embed 0).1 ∧ Q [2] (embed True).1 ∧
  (∀ i : Type, Q [3] (embedOne i).1) ∧
  (∀ i : Point.{0}, Q [4] (embedOne i).1) ∧
  (∀ i : Type 1, Q [5] (embedTwo i).1) ∧
  (∀ i : Point.{1}, Q [6] (embedTwo i).1) ∧
  (∀ t A, Q t A → Q (many t) (List A)) ∧
  (∀ t A u B, Q t A → Q u B → Q (hom t u) (A → B))

def admissible (M : Type 2) (v : Letter) :=
  ∀ Q, closed M Q → Q v.1 v.2.1

def good (M : Type 2) (l : Row) :=
  ∀ v, v ∈ l → admissible M v

theorem exactTypes (M) : closed M (fun t V => ∃ a, tag a = t ∧ Space M a = V) := by
  refine ⟨⟨.point,rfl,rfl⟩,⟨.number,rfl,rfl⟩,⟨.truth,rfl,rfl⟩,fun _ => ⟨.family,rfl,rfl⟩,
    fun _ => ⟨.element,rfl,rfl⟩,fun _ => ⟨.classOf,rfl,rfl⟩,fun _ => ⟨.member,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨a,rfl,rfl⟩
    exact ⟨.series a,rfl,rfl⟩
  rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
  exact ⟨.arrow a b,rfl,rfl⟩

theorem hasShape {M Q} (g : closed M Q) (a) : Q (tag a) (Space M a) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,s,f⟩ := g
  induction a with
  | point => exact h0
  | number => exact h1
  | truth => exact h2
  | family => exact h3 Nat
  | element => exact h4 ⟨Nat,0⟩
  | classOf => exact h5 Type
  | member => exact h6 ⟨Type,Nat⟩
  | series _ ih => exact s _ _ ih
  | arrow _ _ p q => exact f _ _ _ _ p q

theorem allowed {M v} : admissible M v ↔ ∃ x : Coord M, letter x = v := by
  constructor
  · obtain ⟨t,T,u⟩ := v
    intro h
    obtain ⟨a,e,g⟩ := h _ (exactTypes M)
    change tag a = t at e
    change Space M a = T at g
    subst t T
    exact ⟨⟨a,u⟩,rfl⟩
  rintro ⟨⟨a,v⟩,rfl⟩ Q g
  exact hasShape g a

theorem rows {M l} : good M l ↔ ∃ t : List (Coord M), line t = l := by
  constructor
  · intro b
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons x l ih =>
      obtain ⟨v,rfl⟩ := allowed.mp (b x (by simp))
      obtain ⟨t,rfl⟩ := ih (fun y w => b y (by simp [w]))
      exact ⟨v::t,rfl⟩
  rintro ⟨t,rfl⟩ v b
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp b
  exact allowed.mpr ⟨x,rfl⟩
end
end FlatTables

/- FlatRead -/
namespace FlatTables
open Classical Census Harmonics
noncomputable section

def pull (q : Field) : Column := fun M z l => q M z (line l)

def restore (q : Column) : Field := fun M z t => ∃ l, line l = t ∧ q M z l

theorem restores (q) : pull (restore q) = q := by
  funext M z l
  apply propext
  constructor
  · rintro ⟨t,h,e⟩
    rwa [← lineInj h]
  exact fun g => ⟨_,rfl,g⟩

def single (g : Type 2 → Tape → Letter → Prop) : Field :=
  fun M z l => ∃ a r, l = a :: r ∧ g M z a

def double (g : Letter → Letter → Prop) : Field :=
  fun _ _ l => ∃ a b r, l = a :: b :: r ∧ g a b

def triple (g : Letter → Letter → Letter → Prop) : Field :=
  fun _ _ l => ∃ a b c r, l = a :: b :: c :: r ∧ g a b c

theorem one {g} {q : Column}
    (h : ∀ M z, ¬ q M z []) (e : ∀ M z x r, g M z (letter x) ↔ q M z (x::r)) :
    pull (single g) = q := by
  funext M z l
  apply propext
  cases l with
  | nil => simp [pull,single,line,h]
  | cons x t =>
    change (∃ a r, letter x::line t = a::r ∧ g M z a) ↔ q M z (x::t)
    simp only [List.cons.injEq]
    constructor
    · rintro ⟨a,r,⟨u,_⟩,v⟩
      exact (e M z x t).mp (u.symm ▸ v)
    exact fun w => ⟨_,_,⟨rfl,rfl⟩,(e _ _ _ _).mpr w⟩

theorem two {g} {q : ∀ M, Coord M → Coord M → Prop}
    (e : ∀ M x y, g (letter x) (letter y) ↔ q M x y) : pull (double g) = relation q := by
  funext M z l
  apply propext
  cases l with
  | nil => simp [pull,double,line,relation]
  | cons x t => cases t with
    | nil => simp [pull,double,line,relation]
    | cons y t =>
      simp only [pull,double,line,relation,List.map_cons,List.cons.injEq,and_assoc,exists_and_left,exists_eq_left',e]

theorem three {g} {q : ∀ M, Coord M → Coord M → Coord M → Prop}
    (e : ∀ M x y z, g (letter x) (letter y) (letter z) ↔ q M x y z) : pull (triple g) = ternary q := by
  funext M w l
  apply propext
  cases l with
  | nil => simp [pull,triple,line,ternary]
  | cons x t => cases t with
    | nil => simp [pull,triple,line,ternary]
    | cons y t => cases t with
      | nil => simp [pull,triple,line,ternary]
      | cons z t => simp only [pull,triple,line,ternary,List.map_cons,List.cons.injEq,and_assoc,exists_and_left,exists_eq_left',e]

theorem tagOne {M : Type 2} (x : Coord M) (a : Axis) :
    (letter x).1 = tag a ↔ ∃ u, x = (⟨a,u⟩ : Coord M) := by
  cases x with
  | mk b y =>
    constructor
    · intro g
      obtain rfl : b = a := tagInj g
      exact ⟨_,rfl⟩
    rintro ⟨_,e⟩
    exact congrArg (fun v : Coord M => tag v.1) e

theorem same {M} {x y : Coord M} : letter x = letter y ↔ x = y :=
  ⟨letterInj,congrArg letter⟩
end
end FlatTables

/- FlatSimple -/
namespace FlatTables
open Classical Census Harmonics
noncomputable section

def hasTag (t : Tag) := single fun _ _ x => x.1 = t

def identity := double fun x y => x = y

def raised := single fun _ _ x => x = ([2],embed True)

def zero := single fun _ _ x => x = ([1],embed 0)

def nextTo := double fun x y => ∃ i : Nat, x = ([1],embed i) ∧ y = ([1],embed (i+1))

def lit := single fun _ z x => ∃ i, x = ([1],embed i) ∧ z i = true

def owner := double fun x y => ∃ i : Point.{0}, x = ([4],embedOne i) ∧ y = ([3],embedOne i.1)

def ownerUp := double fun x y => ∃ i : Point.{1}, x = ([6],embedTwo i) ∧ y = ([5],embedTwo i.1)

theorem readTag (a) : pull (hasTag (tag a)) = valid a := by
  apply one
  · simp [valid]
  intro M z x r
  rw [tagOne]
  simp [valid]

theorem readEq : pull identity = equation := two fun _ _ _ => same

theorem readTruth : pull raised = sign := by
  apply one
  · simp [sign]
  intro M z x r
  change letter x = letter (M:=M) ⟨.truth,ULift.up True⟩ ↔ _
  simp [same,sign]

theorem readZero : pull zero = origin := by
  apply one
  · simp [origin]
  intro M z x r
  change letter x = letter (M:=M) ⟨.number,ULift.up 0⟩ ↔ _
  simp [same,origin]

theorem readBit : pull lit = bitAt := by
  apply one
  · simp [bitAt]
  intro M z x r
  change (∃ i, letter x = letter (M:=M) ⟨.number,ULift.up i⟩ ∧ z i = true) ↔ _
  simp [same,bitAt]

theorem readNext : pull nextTo = successor := by
  apply two
  intro M x y
  change (∃ i : Nat, letter x = letter (M:=M) ⟨.number,ULift.up i⟩ ∧
    letter y = letter (M:=M) ⟨.number,ULift.up (i+1)⟩) ↔ _
  simp [same]

theorem readOwner : pull owner = baseOf := by
  apply two
  intro M x y
  change (∃ i : Point.{0}, letter x = letter (M:=M) ⟨.element,ULift.up i⟩ ∧
    letter y = letter (M:=M) ⟨.family,ULift.up i.1⟩) ↔ _
  simp [same]

theorem readUp : pull ownerUp = fiberOf := by
  apply two
  intro M x y
  change (∃ i : Point.{1}, letter x = letter (M:=M) ⟨.member,i⟩ ∧
    letter y = letter (M:=M) ⟨.classOf,i.1⟩) ↔ _
  simp [same]
end
end FlatTables

/- FlatHard -/
namespace FlatTables
open Classical Census Harmonics
noncomputable section

def call := triple fun f x y => f.1 = hom x.1 y.1 ∧ observed f.2 x.2 y.2

def blank := single fun M _ x =>
  ∃ a V, (∀ Q, closed M Q → Q a V) ∧ x = (many a,embedTwo ([] : List V))

def moreWords := triple fun x s t =>
  s.1 = many x.1 ∧ t.1 = many x.1 ∧ appendable x.2 s.2 t.2

theorem readCall : pull call = action := by
  apply three
  rintro M ⟨c,f⟩ ⟨a,x⟩ ⟨b,y⟩
  constructor
  · rintro ⟨h,g,e,v⟩
    have t : c = .arrow a b := tagInj h
    subst c
    have u : f = g := eq_of_heq (Sigma.mk.inj e).2
    have s : g x = y := v
    refine ⟨a,b,f,x,rfl,rfl,?_⟩
    rw [u,s]
  rintro ⟨i,j,q,v,e,w,r⟩
  cases e
  cases w
  cases r
  exact ⟨rfl,_,rfl,rfl⟩

theorem readBlank : pull blank = emptyList := by
  apply one
  · simp [emptyList]
  intro M z x r
  constructor
  · rintro ⟨a,V,h,g⟩
    obtain ⟨i,rfl,rfl⟩ := h _ (exactTypes M)
    have t : x = ⟨.series i,[]⟩ := letterInj g
    exact ⟨_,_,congrArg (·::r) t⟩
  rintro ⟨a,_,e⟩
  rw [(List.cons.inj e).1]
  exact ⟨tag a,Space M a,fun _ q => hasShape q a,rfl⟩

theorem readWords : pull moreWords = joins := by
  apply three
  rintro M ⟨a,x⟩ ⟨b,s⟩ ⟨c,t⟩
  constructor
  · rintro ⟨h,g,l,e,w⟩
    have u : b = .series a := tagInj h
    have v : c = .series a := tagInj g
    subst b c
    have i : s = l := eq_of_heq (Sigma.mk.inj e).2
    have j : t = x::l := eq_of_heq (Sigma.mk.inj w).2
    subst s t
    exact ⟨_,_,_,rfl,rfl,rfl⟩
  rintro ⟨i,v,q,e,w,r⟩
  cases e
  cases w
  cases r
  exact ⟨rfl,rfl,_,rfl,rfl⟩

def basic :=
  [identity,call,raised,zero,nextTo,lit,owner,ownerUp,blank,moreWords]

theorem readAll : basic.map pull = atoms := by
  simp only [basic,List.map_cons,List.map_nil,readEq,readCall,readTruth,readZero,readNext,
    readBit,readOwner,readUp,readBlank,readWords,atoms]
end
end FlatTables

/- FlatLevels -/
namespace FlatTables
open Classical Census Harmonics
noncomputable section

abbrev Palette := Field → Prop

def initial : List Tag := [[0],[1],[2],[3],[4],[5],[6]]

def stages : Nat → List Tag
  | 0 => initial
  | n+1 =>
    let d := stages n
    d ++ d.map many ++ d.flatMap fun a => d.map (hom a)

theorem headTags : generators.map tag = initial := rfl

theorem allTags (k) : (axes k).map tag = stages k := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [stages,← h,axes,List.map_append,List.map_append,List.map_map,List.map_flatMap]
    congr 1
    · rw [List.map_map]
      rfl
    rw [List.flatMap_map]
    refine congrArg (fun f => (axes k).flatMap f) ?_
    funext x
    simp only [List.map_map]
    rfl

def through (s : Palette) (q : Column) := ∃ p, s p ∧ pull p = q

def typing (l : List Tag) (p : Field) := ∃ t, t ∈ l ∧ p = hasTag t

theorem typed {l : List Axis} {q} :
    through (typing (l.map tag)) q ↔ ∃ a ∈ l, q = valid a := by
  constructor
  · rintro ⟨_,⟨t,h,rfl⟩,rfl⟩
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp h
    exact ⟨a,b,readTag a⟩
  rintro ⟨a,b,rfl⟩
  exact ⟨_,⟨_,List.mem_map_of_mem b,rfl⟩,readTag a⟩

def beginWith (p : Field) := p ∈ basic ∨ typing initial p

theorem started : through beginWith =
    (fun q => q ∈ atoms ∨ ∃ a ∈ generators, q = valid a) := by
  funext q
  apply propext
  rw [← readAll,← typed]
  change (∃ p, (p ∈ basic ∨ typing initial p) ∧ pull p = q) ↔ _
  simp only [List.mem_map,headTags,through,or_and_right,exists_or]

def coarse (s : Palette) (p : Field) :=
  ∀ M z l N w t, good M l → good N t →
    (∀ r, s r → (r M z l ↔ r N w t)) → (p M z l ↔ p N w t)

theorem coarseRead (s p) : coarse s p ↔ span (through s) (pull p) := by
  constructor
  · intro g M z l N w t h
    exact g _ _ _ _ _ _ (rows.mpr ⟨l,rfl⟩) (rows.mpr ⟨t,rfl⟩)
      (fun r e => h (pull r) ⟨r,e,rfl⟩)
  intro h M z l N w t g f u
  obtain ⟨l,rfl⟩ := rows.mp g
  obtain ⟨t,rfl⟩ := rows.mp f
  apply h M z l N w t
  rintro _ ⟨r,v,rfl⟩
  exact u _ v

theorem throughCoarse (s) : through (coarse s) = span (through s) := by
  funext q
  apply propext
  constructor
  · rintro ⟨r,p,rfl⟩
    exact (coarseRead _ _).mp p
  intro h
  exact ⟨restore q,(coarseRead _ _).mpr (by rwa [restores]),restores q⟩
end
end FlatTables

/- FlatMoves -/
namespace FlatTables
open Classical Census Harmonics
noncomputable section

def loseOne : Row → Row
  | [] => []
  | x :: l => x :: l.tail

def flip : Row → Row
  | [] => []
  | [x] => [x]
  | x :: y :: r => y :: x :: r

def cycle : Row → Row
  | [] => []
  | [x] => [x]
  | [x,y] => [x,y]
  | x :: y :: z :: r => y :: z :: x :: r

def vary (p : Field) : Field := fun M z l => ∃ x, admissible M x ∧ p M z (x::l)

def remove (p : Field) : Field := fun M z l => p M z l.tail

def bypass (p : Field) : Field := fun M z l => p M z (loseOne l)

def reverseTwo (p : Field) : Field := fun M z l => p M z (flip l)

def turn (p : Field) : Field := fun M z l => p M z (cycle l)

theorem varies (p) : pull (vary p) = extra (pull p) := by
  funext M z l
  apply propext
  constructor
  · rintro ⟨x,a,h⟩
    obtain ⟨x,rfl⟩ := allowed.mp a
    exact ⟨x,h⟩
  rintro ⟨x,h⟩
  exact ⟨_,allowed.mpr ⟨x,rfl⟩,h⟩

theorem removes (p) : pull (remove p) = drop (pull p) := by
  funext M z l
  cases l <;> rfl

theorem bypasses (p) : pull (bypass p) = skip (pull p) := by
  funext M z l
  cases l with
  | nil => rfl
  | cons _ l => cases l <;> rfl

theorem reversed (p) : pull (reverseTwo p) = exchange (pull p) := by
  funext M z l
  cases l with
  | nil => rfl
  | cons _ l => cases l <;> rfl

theorem turns (p) : pull (turn p) = rotate (pull p) := by
  funext M z l
  cases l with
  | nil => rfl
  | cons _ l => cases l with
    | nil => rfl
    | cons _ l => cases l <;> rfl

def changes := [vary,remove,bypass,reverseTwo,turn]

theorem changeList (p) :
    (changes.map fun f => pull (f p)) = (operations.map fun f => f (pull p)) := by
  simp only [changes,operations,List.map_cons,List.map_nil,varies,removes,bypasses,reversed,turns]

def update (n : Nat) (s : Palette) (p : Field) :=
  typing (stages n) p ∨ s p ∨ (∃ f ∈ changes, ∃ r, s r ∧ p = f r)

theorem updateRead (n s) :
    through (update n s) = generatorsAt n (through s) := by
  funext p
  apply propext
  unfold generatorsAt
  rw [← typed,allTags]
  constructor
  · rintro ⟨q,h,rfl⟩
    rcases h with h|h|⟨f,u,r,v,rfl⟩
    · exact .inl ⟨_,h,rfl⟩
    · exact .inr (.inl ⟨_,h,rfl⟩)
    have b : pull (f r) ∈ operations.map (fun g => g (pull r)) := by
      rw [← changeList]
      exact List.mem_map_of_mem u
    obtain ⟨g,t,e⟩ := List.mem_map.mp b
    exact .inr (.inr ⟨_,t,_,⟨r,v,rfl⟩,e.symm⟩)
  rintro (⟨q,h,rfl⟩ | ⟨q,h,rfl⟩ | ⟨g,t,_,⟨r,v,rfl⟩,rfl⟩)
  · exact ⟨_,.inl h,rfl⟩
  · exact ⟨_,.inr (.inl h),rfl⟩
  have b : g (pull r) ∈ changes.map (fun f => pull (f r)) := by
    rw [changeList]
    exact List.mem_map_of_mem t
  obtain ⟨f,u,e⟩ := List.mem_map.mp b
  exact ⟨_,.inr (.inr ⟨_,u,r,v,rfl⟩),e⟩
end
end FlatTables

/- FlatMatch -/
namespace FlatTables
open Classical Census Harmonics
noncomputable section

def layers : Nat → Palette
  | 0 => coarse beginWith
  | k+1 => coarse (update (k+1) (layers k))

def selected (p : Test) :=
  ∃ q, layers (2^17) q ∧ p = fun z => ∃ M, q M z []

theorem everyLayer (k) : through (layers k) = algebra k := by
  induction k with
  | zero => rw [layers,throughCoarse,started,algebra]
  | succ k ih => rw [layers,throughCoarse,updateRead,ih,algebra]

theorem selection : selected = panel := by
  have e : rounds = 2^17 := rfl
  funext p
  apply propext
  unfold panel
  rw [e,← everyLayer]
  constructor
  · rintro ⟨q,a,rfl⟩
    exact ⟨_,⟨q,a,rfl⟩,rfl⟩
  rintro ⟨_,⟨q,a,rfl⟩,rfl⟩
  exact ⟨q,a,rfl⟩

def maximum (n : Nat) :=
  shattered selected n ∧ ∀ k, shattered selected k → ¬ n < k

theorem decides (n) : maximum n ↔ TreeColors.ninetyThirdEntry = n := by
  have h := TreeColors.ninetyThirdExact
  rw [maximum,selection]
  constructor
  · intro a
    exact Nat.le_antisymm (Nat.le_of_not_gt (a.2 _ h.1)) (h.2 _ a.1)
  rintro rfl
  exact ⟨h.1,fun k u => Nat.not_lt_of_le (h.2 k u)⟩
end
end FlatTables

/- HarmonicsLengths -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}
set_option maxHeartbeats 1100000
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_length (e : Desk I) (t : Form F 16) :
    Gate (F:=wires (buses F) Clock) e (fun Y _ => @List.length (F Y)) 200 := by
  have l := t.list
  have f := l.map Form.num
  let b := e.with f
  let c := b.with t
  have op := f.here e
  have a := (op.ap (Gate.nil t b)).test (Gate.zero b)
  have u := (op.under t).under l
  have x := (t.here b).under l
  have xs := l.here c
  have z := t.every (l.every ((u.ap (x.cons xs)).test (u.ap xs).succ))
  apply Gate.grow
  · refine f.solve (a.and z) ?_
    intro Y i g
    dsimp only
    constructor
    · rintro ⟨s,r⟩
      funext x
      induction x with
      | nil => exact s.symm
      | cons y l h => rw [r,← h,List.length_cons]
    rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_member (e : Desk I) (t : Form F 16) :
    Gate (F:=wires (buses F) (wires F Flag)) e
      (fun _ _ l i => i ∈ l) 370 := by
  have s := t.list
  let b := e.with s
  let c := b.with t
  let d := c.with s
  let g := d.with s
  have j := (t.here b).under s
  have l := (((s.here e).under t).under s).under s
  have left := (s.here c).under s
  have v := ((Gate.l_append g t).ap left).ap ((j.under s).cons (s.here d))
  have h := s.some (s.some (l.test v))
  apply Gate.grow
  · refine (s.abstract (t.map Form.truth) (t.abstract Form.truth h)).congr ?_
    exact fun _ _ => funext fun _ => funext fun _ => propext List.mem_iff_append.symm
  decide

theorem Gate.toggle {x : ∀ Y, I Y → Bool} (s : Gate (F:=fixedAt Bool) e x n) :
    Gate (F:=fixedAt Bool) e (fun Y i => !(x Y i)) (n+10) := by
  have z := Form.bit.here e
  apply Gate.grow
  · refine Form.bit.solve (((s.under Form.bit).test z).neg) ?_
    intro Y i j
    dsimp only
    cases x Y i <;> cases j <;> simp
  omega
end
end Harmonics

/- HarmonicsAlphabet -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_many {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses Clock) (buses Clock))) e (fun _ _ => @FlatTables.many) 40 := by
  apply Gate.grow
  · let h1 := Form.num.list
    exact (h1.abstract h1 ((Gate.nat 7 (e.with h1)).cons (h1.here e)))
  decide

theorem Gate.q_hom {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses Clock) (wires (buses Clock) (buses Clock)))) e (fun _ _ => @FlatTables.hom) 242 := by
  apply Gate.grow
  · let h1 := Form.num.list
    let h2 := e.with h1
    let h3 := h2.with h1
    let h5 := Form.num.fix (by decide)
    let h8 := (h1.here e).under h1
    let h14 := ((Gate.l_length h3 h5).ap h8).cons (((Gate.l_append h3 h5).ap h8).ap (h1.here h2))
    exact (h1.abstract (h1.map h1) (h1.abstract h1 ((Gate.nat 8 h3).cons h14)))
  decide

theorem Gate.q_closed {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires (buses Clock) (wires (fixedAt (Type 2)) Flag)) Flag))) e (fun _ _ => @FlatTables.closed) 460 := by
  apply Gate.grow
  · let h1 := e.with Form.space
    let h2 := Form.num.list
    let h4 := h2.map (Form.space.map Form.truth)
    let h5 := h1.with h4
    let h6 := h4.here h1
    let h7 := Gate.nat 0 h5
    let h8 := Gate.nil Form.num h5
    let h27 := h5.with Form.fam
    let h35 := ((Form.fam.here h5).object).home
    let h37 := Form.fam.every (((h6.under Form.fam).ap ((Gate.nat 3 h27).cons (Gate.nil Form.num h27))).ap h35)
    let h38 := h5.with Form.element
    let h46 := ((Form.element.here h5).item).home
    let h47 := ((h6.under Form.element).ap ((Gate.nat 4 h38).cons (Gate.nil Form.num h38))).ap h46
    let h49 := h5.with Form.classOf
    let h57 := ((Form.classOf.here h5).level).home
    let h58 := ((h6.under Form.classOf).ap ((Gate.nat 5 h49).cons (Gate.nil Form.num h49))).ap h57
    let h60 := h5.with Form.member
    let h68 := ((Form.member.here h5).higher).home
    let h70 := Form.member.every (((h6.under Form.member).ap ((Gate.nat 6 h60).cons (Gate.nil Form.num h60))).ap h68)
    let h71 := h5.with h2
    let h72 := h71.with Form.space
    let h74 := (h6.under h2).under Form.space
    let h76 := (h2.here h5).under Form.space
    let h78 := Form.space.here h71
    let h86 := Form.space.every (((h74.ap h76).ap h78).imp ((h74.ap ((Gate.q_many h72).ap h76)).ap (h78.series)))
    let h88 := h72.with h2
    let h91 := (h74.under h2).under Form.space
    let h93 := (h76.under h2).under Form.space
    let h96 := (h78.under h2).under Form.space
    let h99 := (h2.here h72).under Form.space
    let h101 := Form.space.here h88
    let h108 := (h91.ap (((Gate.q_hom (h88.with Form.space)).ap h93).ap h99)).ap (h96.hom h101)
    let h112 := h2.every (Form.space.every (((h91.ap h93).ap h96).imp (((h91.ap h99).ap h101).imp h108)))
    let h117 := (Form.classOf.every h58).and (h70.and ((h2.every h86).and (h2.every (Form.space.every h112))))
    let h119 := h37.and ((Form.element.every h47).and h117)
    let h120 := ((h6.ap ((Gate.nat 2 h5).cons h8)).ap (((Gate.trueVal h5).assertion).home)).and h119
    let h121 := ((h6.ap ((Gate.nat 1 h5).cons h8)).ap ((h7.natural).home)).and h120
    let h123 := h4.abstract Form.truth (((h6.ap (h7.cons h8)).ap ((Form.space.here e).under h4)).and h121)
    exact (Form.space.abstract (h4.map Form.truth) h123)
  decide

theorem Gate.q_admissible {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (bundle (buses Clock) (fixedAt Point.{2})) Flag))) e (fun _ _ => @FlatTables.admissible) 520 := by
  apply Gate.grow
  · let h1 := e.with Form.space
    let h2 := Form.num.list
    let h3 := h2.pair Form.point
    let h4 := h1.with h3
    let h6 := h2.map (Form.space.map Form.truth)
    let h13 := h6.here h4
    let h16 := (h3.here h1).under h6
    let h21 := (h13.ap (h16.first)).ap ((h16.second).home)
    let h23 := h6.every ((((Gate.q_closed (h4.with h6)).ap (((Form.space.here e).under h3).under h6)).ap h13).imp h21)
    exact (Form.space.abstract (h3.map Form.truth) (h3.abstract Form.truth h23))
  decide

theorem Gate.q_good {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) e (fun _ _ => @FlatTables.good) 600 := by
  apply Gate.grow
  · let h1 := e.with Form.space
    let h3 := (Form.num.list).pair Form.point
    let h4 := h3.list
    let h5 := h1.with h4
    let h6 := h5.with h3
    let h12 := h3.here h5
    let h19 := ((Gate.q_admissible h6).ap (((Form.space.here e).under h4).under h3)).ap h12
    let h21 := h3.every ((((Gate.l_member h6 (h3.fix (by decide))).ap ((h4.here h1).under h3)).ap h12).imp h19)
    exact (Form.space.abstract (h4.map Form.truth) (h4.abstract Form.truth h21))
  decide
end
end Harmonics

/- HarmonicsAtoms -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_single {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (bundle (buses Clock) (fixedAt Point.{2})) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.single) 130 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h3 := (Form.num.list).pair Form.point
    let h6 := Form.space.map (h1.map (h3.map Form.truth))
    let h7 := e.with h6
    let h8 := h7.with Form.space
    let h9 := h8.with h1
    let h10 := h3.list
    let h11 := h9.with h10
    let h12 := h11.with h3
    let h13 := h12.with h10
    let h18 := (h3.here h11).under h10
    let h32 := ((((Form.space.here h7).under h1).under h10).under h3).under h10
    let h37 := (((h1.here h8).under h10).under h3).under h10
    let h39 := ((((((((h6.here e).under Form.space).under h1).under h10).under h3).under h10).ap h32).ap h37).ap h18
    let h42 := h3.some (h10.some (((((h10.here h9).under h3).under h10).test (h18.cons (h10.here h12))).and h39))
    let h44 := h10.map Form.truth
    let h46 := h1.map h44
    let h48 := Form.space.map h46
    exact (h6.abstract h48 (Form.space.abstract h46 (h1.abstract h44 (h10.abstract Form.truth h42))))
  decide

theorem Gate.q_double {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (bundle (buses Clock) (fixedAt Point.{2})) (wires (bundle (buses Clock) (fixedAt Point.{2})) Flag)) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.double) 150 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h4 := h2.map (h2.map Form.truth)
    let h7 := Form.num.map Form.bit
    let h8 := ((e.with h4).with Form.space).with h7
    let h9 := h2.list
    let h10 := h8.with h9
    let h11 := h10.with h2
    let h12 := h11.with h2
    let h13 := h12.with h9
    let h20 := ((h2.here h10).under h2).under h9
    let h22 := (h2.here h11).under h9
    let h35 := ((((((((h4.here e).under Form.space).under h7).under h9).under h2).under h2).under h9).ap h20).ap h22
    let h36 := (((((h9.here h8).under h2).under h2).under h9).test (h20.cons (h22.cons (h9.here h12)))).and h35
    let h41 := h9.map Form.truth
    let h43 := h7.map h41
    let h44 := Form.space.abstract h43 (h7.abstract h41 (h9.abstract Form.truth (h2.some (h2.some (h9.some h36)))))
    exact (h4.abstract (Form.space.map h43) h44)
  decide

theorem Gate.q_triple {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (bundle (buses Clock) (fixedAt Point.{2})) (wires (bundle (buses Clock) (fixedAt Point.{2})) (wires (bundle (buses Clock) (fixedAt Point.{2})) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.triple) 170 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h5 := h2.map (h2.map (h2.map Form.truth))
    let h8 := Form.num.map Form.bit
    let h9 := ((e.with h5).with Form.space).with h8
    let h10 := h2.list
    let h11 := h9.with h10
    let h12 := h11.with h2
    let h13 := h12.with h2
    let h14 := h13.with h2
    let h15 := h14.with h10
    let h24 := (((h2.here h11).under h2).under h2).under h10
    let h27 := ((h2.here h12).under h2).under h10
    let h29 := (h2.here h13).under h10
    let h33 := h24.cons (h27.cons (h29.cons (h10.here h14)))
    let h42 := (((((((h5.here e).under Form.space).under h8).under h10).under h2).under h2).under h2).under h10
    let h45 := ((h42.ap h24).ap h27).ap h29
    let h48 := h2.some (h10.some (((((((h10.here h9).under h2).under h2).under h2).under h10).test h33).and h45))
    let h52 := h10.map Form.truth
    let h54 := h8.map h52
    let h55 := Form.space.abstract h54 (h8.abstract h52 (h10.abstract Form.truth (h2.some (h2.some h48))))
    exact (h5.abstract (Form.space.map h54) h55)
  decide

theorem Gate.q_hasTag {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses Clock) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.hasTag) 240 := by
  apply Gate.grow
  · let h1 := Form.num.list
    let h2 := e.with h1
    let h5 := Form.num.map Form.bit
    let h6 := (h2.with Form.space).with h5
    let h7 := h1.pair Form.point
    let h8 := h6.with h7
    let h16 := h7.abstract Form.truth (((h7.here h6).first).test ((((h1.here e).under Form.space).under h5).under h7))
    let h17 := h7.map Form.truth
    let h25 := Form.space.map (h5.map ((h7.list).map Form.truth))
    exact (h1.abstract h25 ((Gate.q_single h2).ap (Form.space.abstract (h5.map h17) (h5.abstract h17 h16))))
  decide

theorem Gate.q_identity {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.identity) 249 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h12 := h3.abstract (h3.map Form.truth) (h3.abstract Form.truth (((h3.here e).under h3).test (h3.here h4)))
    exact ((Gate.q_double e).ap h12)
  decide

theorem Gate.q_raised {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.raised) 258 := by
  apply Gate.grow
  · let h3 := Form.num.map Form.bit
    let h4 := (e.with Form.space).with h3
    let h6 := (Form.num.list).pair Form.point
    let h7 := h4.with h6
    let h15 := (h6.here h4).test (((Gate.nat 2 h7).cons (Gate.nil Form.num h7)).pair ((Gate.trueVal h7).assertion))
    let h17 := h6.map Form.truth
    let h21 := (Gate.q_single e).ap (Form.space.abstract (h3.map h17) (h3.abstract h17 (h6.abstract Form.truth h15)))
    exact h21
  decide

theorem Gate.q_zero {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.zero) 267 := by
  apply Gate.grow
  · let h3 := Form.num.map Form.bit
    let h4 := (e.with Form.space).with h3
    let h6 := (Form.num.list).pair Form.point
    let h7 := h4.with h6
    let h15 := (h6.here h4).test (((Gate.nat 1 h7).cons (Gate.nil Form.num h7)).pair ((Gate.nat 0 h7).natural))
    let h17 := h6.map Form.truth
    let h21 := (Gate.q_single e).ap (Form.space.abstract (h3.map h17) (h3.abstract h17 (h6.abstract Form.truth h15)))
    exact h21
  decide

theorem Gate.q_nextTo {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.nextTo) 276 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h6 := h5.with Form.num
    let h10 := Gate.nat 1 h6
    let h12 := h10.cons (Gate.nil Form.num h6)
    let h13 := Form.num.here h5
    let h24 := ((h3.here h4).under Form.num).test (h12.pair ((((Gate.l_add h6).ap h13).ap h10).natural))
    let h26 := Form.num.some (((((h3.here e).under h3).under Form.num).test (h12.pair (h13.natural))).and h24)
    exact ((Gate.q_double e).ap (h3.abstract (h3.map Form.truth) (h3.abstract Form.truth h26)))
  decide

theorem Gate.q_lit {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.lit) 285 := by
  apply Gate.grow
  · let h2 := e.with Form.space
    let h3 := Form.num.map Form.bit
    let h4 := h2.with h3
    let h6 := (Form.num.list).pair Form.point
    let h7 := h4.with h6
    let h8 := h7.with Form.num
    let h14 := Form.num.here h7
    let h17 := ((h6.here h4).under Form.num).test (((Gate.nat 1 h8).cons (Gate.nil Form.num h8)).pair (h14.natural))
    let h25 := Form.num.some (h17.and (((((h3.here h2).under h6).under Form.num).ap h14).test (Gate.trueBit h8)))
    let h27 := h6.map Form.truth
    let h31 := (Gate.q_single e).ap (Form.space.abstract (h3.map h27) (h3.abstract h27 (h6.abstract Form.truth h25)))
    exact h31
  decide

theorem Gate.q_owner {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.owner) 294 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h6 := h5.with Form.element
    let h11 := Gate.nil Form.num h6
    let h13 := Form.element.here h5
    let h24 := ((h3.here h4).under Form.element).test (((Gate.nat 3 h6).cons h11).pair ((h13.base).object))
    let h25 := ((((h3.here e).under h3).under Form.element).test (((Gate.nat 4 h6).cons h11).pair (h13.item))).and h24
    let h30 := (Gate.q_double e).ap (h3.abstract (h3.map Form.truth) (h3.abstract Form.truth (Form.element.some h25)))
    exact h30
  decide

theorem Gate.q_ownerUp {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.ownerUp) 303 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h6 := h5.with Form.member
    let h11 := Gate.nil Form.num h6
    let h13 := Form.member.here h5
    let h16 := (((h3.here e).under h3).under Form.member).test (((Gate.nat 6 h6).cons h11).pair (h13.higher))
    let h25 := h16.and (((h3.here h4).under Form.member).test (((Gate.nat 5 h6).cons h11).pair ((h13.fiber).level)))
    let h30 := (Gate.q_double e).ap (h3.abstract (h3.map Form.truth) (h3.abstract Form.truth (Form.member.some h25)))
    exact h30
  decide

theorem Gate.q_call {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.call) 312 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h9 := ((h3.here e).under h3).under h3
    let h13 := (h3.here h4).under h3
    let h16 := h3.here h5
    let h23 := (h9.second).probed (h13.second) (h16.second)
    let h24 := ((h9.first).test (((Gate.q_hom (h5.with h3)).ap (h13.first)).ap (h16.first))).and h23
    let h26 := h3.map Form.truth
    exact ((Gate.q_triple e).ap (h3.abstract (h3.map h26) (h3.abstract h26 (h3.abstract Form.truth h24))))
  decide

theorem Gate.q_blank {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.blank) 650 := by
  apply Gate.grow
  · let h3 := Form.num.map Form.bit
    let h4 := (e.with Form.space).with h3
    let h5 := Form.num.list
    let h6 := h5.pair Form.point
    let h7 := h4.with h6
    let h8 := h7.with h5
    let h9 := h8.with Form.space
    let h11 := h5.map (Form.space.map Form.truth)
    let h19 := (((((Form.space.here e).under h3).under h6).under h5).under Form.space).under h11
    let h21 := h11.here h9
    let h24 := (h5.here h7).under Form.space
    let h27 := Form.space.here h8
    let h30 := (((Gate.q_closed (h9.with h11)).ap h19).ap h21).imp ((h21.ap (h24.under h11)).ap (h27.under h11))
    let h39 := (((h6.here h4).under h5).under Form.space).test (((Gate.q_many h9).ap h24).pair (h27.emptyBus))
    let h44 := h6.map Form.truth
    let h45 := h3.abstract h44 (h6.abstract Form.truth (h5.some (Form.space.some ((h11.every h30).and h39))))
    exact ((Gate.q_single e).ap (Form.space.abstract (h3.map h44) h45))
  decide

theorem Gate.q_moreWords {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.moreWords) 360 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h8 := (h3.here h4).under h3
    let h13 := ((h3.here e).under h3).under h3
    let h15 := (Gate.q_many (h5.with h3)).ap (h13.first)
    let h17 := h3.here h5
    let h25 := ((h8.first).test h15).and (((h17.first).test h15).and ((h13.second).linked (h8.second) (h17.second)))
    let h27 := h3.map Form.truth
    exact ((Gate.q_triple e).ap (h3.abstract (h3.map h27) (h3.abstract h27 (h3.abstract Form.truth h25))))
  decide

theorem Gate.q_basic {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(buses (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.basic) 680 := by
  apply Gate.grow
  · let h17 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h21 := (Gate.q_ownerUp e).cons ((Gate.q_blank e).cons ((Gate.q_moreWords e).cons (Gate.nil h17 e)))
    let h25 := (Gate.q_zero e).cons ((Gate.q_nextTo e).cons ((Gate.q_lit e).cons ((Gate.q_owner e).cons h21)))
    exact ((Gate.q_identity e).cons ((Gate.q_call e).cons ((Gate.q_raised e).cons h25)))
  decide

theorem Gate.q_initial {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(buses (buses Clock))) e (fun _ _ => @FlatTables.initial) 50 := by
  apply Gate.grow
  · let h2 := Gate.nil Form.num e
    let h19 := ((Gate.nat 5 e).cons h2).cons (((Gate.nat 6 e).cons h2).cons (Gate.nil (Form.num.list) e))
    let h22 := ((Gate.nat 2 e).cons h2).cons (((Gate.nat 3 e).cons h2).cons (((Gate.nat 4 e).cons h2).cons h19))
    exact (((Gate.nat 0 e).cons h2).cons (((Gate.nat 1 e).cons h2).cons h22))
  decide

theorem Gate.q_typing {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses (buses Clock)) (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag))) e (fun _ _ => @FlatTables.typing) 480 := by
  apply Gate.grow
  · let h1 := Form.num.list
    let h2 := h1.list
    let h3 := e.with h2
    let h9 := Form.space.map ((Form.num.map Form.bit).map (((h1.pair Form.point).list).map Form.truth))
    let h10 := h3.with h9
    let h11 := h10.with h1
    let h18 := h1.here h10
    let h24 := ((h9.here h3).under h1).test ((Gate.q_hasTag h11).ap h18)
    let h25 := (((Gate.l_member h11 (h1.fix (by decide))).ap (((h2.here e).under h9).under h1)).ap h18).and h24
    exact (h2.abstract (h9.map Form.truth) (h9.abstract Form.truth (h1.some h25)))
  decide

theorem Gate.q_beginWith {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag)) e (fun _ _ => @FlatTables.beginWith) 700 := by
  apply Gate.grow
  · let h7 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h8 := e.with h7
    let h13 := h7.here e
    let h18 := ((Gate.q_typing h8).ap (Gate.q_initial h8)).ap h13
    let h20 := h7.abstract Form.truth ((((Gate.l_member h8 (h7.fix (by decide))).ap (Gate.q_basic h8)).ap h13).or h18)
    exact h20
  decide

theorem Gate.q_coarse {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag) (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag))) e (fun _ _ => @FlatTables.coarse) 780 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h4 := ((Form.num.list).pair Form.point).list
    let h7 := Form.space.map (h1.map (h4.map Form.truth))
    let h8 := h7.map Form.truth
    let h9 := e.with h8
    let h10 := h9.with h7
    let h11 := h10.with Form.space
    let h12 := h11.with h1
    let h13 := h12.with h4
    let h14 := h13.with Form.space
    let h15 := h14.with h1
    let h16 := h15.with h4
    let h17 := Gate.q_good h16
    let h23 := (((((Form.space.here h10).under h1).under h4).under Form.space).under h1).under h4
    let h28 := (((h4.here h12).under Form.space).under h1).under h4
    let h32 := ((Form.space.here h13).under h1).under h4
    let h34 := h4.here h15
    let h36 := h16.with h7
    let h44 := (((((((h8.here e).under h7).under Form.space).under h1).under h4).under Form.space).under h1).under h4
    let h46 := h7.here h16
    let h54 := ((((h1.here h11).under h4).under Form.space).under h1).under h4
    let h62 := (h1.here h14).under h4
    let h66 := ((h46.ap (h32.under h7)).ap (h62.under h7)).ap (h34.under h7)
    let h68 := ((h44.under h7).ap h46).imp ((((h46.ap (h23.under h7)).ap (h54.under h7)).ap (h28.under h7)).iff h66)
    let h76 := ((((((h7.here h9).under Form.space).under h1).under h4).under Form.space).under h1).under h4
    let h84 := (h7.every h68).imp ((((h76.ap h23).ap h54).ap h28).iff (((h76.ap h32).ap h62).ap h34))
    let h89 := Form.space.every (h1.every (h4.every (((h17.ap h23).ap h28).imp (((h17.ap h32).ap h34).imp h84))))
    exact (h8.abstract h8 (h7.abstract Form.truth (Form.space.every (h1.every (h4.every h89)))))
  decide
end
end Harmonics

/- HarmonicsDynamics -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_stages {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (buses (buses Clock)))) e (fun _ _ => @FlatTables.stages) 840 := by
  apply Gate.grow
  · let h1 := Form.num.list
    let h2 := h1.list
    let h3 := Form.num.map h2
    let h4 := e.with h3
    let h5 := h3.here e
    let h10 := h4.with Form.num
    let h11 := h5.under Form.num
    let h12 := Form.num.here h4
    let h15 := h1.fix (by decide)
    let h16 := Gate.l_append h10 h15
    let h17 := h11.ap h12
    let h26 := h10.with h1
    let h35 := ((Gate.l_map h26 h15 h15).ap ((Gate.q_hom h26).ap (h1.here h10))).ap ((h11.under h1).ap (h12.under h1))
    let h38 := ((Gate.l_flatMap h10 h15 h15).ap (h1.abstract h2 h35)).ap h17
    let h39 := (h16.ap ((h16.ap h17).ap (((Gate.l_map h10 h15 h15).ap (Gate.q_many h10)).ap h17))).ap h38
    let h42 := ((h5.ap (Gate.nat 0 h4)).test (Gate.q_initial h4)).and (Form.num.every ((h11.ap (h12.succ)).test h39))
    refine h3.solve h42 ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [FlatTables.stages.eq_2,b,← h]; rfl
    rintro rfl
    exact ⟨FlatTables.stages.eq_1,FlatTables.stages.eq_2⟩
  decide

theorem Gate.q_loseOne {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) (buses (bundle (buses Clock) (fixedAt Point.{2}))))) e (fun _ _ => @FlatTables.loseOne) 410 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h3 := h2.list
    let h4 := h3.map h3
    let h5 := e.with h4
    let h6 := h4.here e
    let h7 := Gate.nil h2 h5
    let h10 := h5.with h2
    let h15 := (h2.here h5).under h3
    let h16 := h3.here h10
    let h22 := h15.cons ((Gate.l_tail (h10.with h3) (h2.fix (by decide))).ap h16)
    let h26 := ((h6.ap h7).test h7).and (h2.every (h3.every ((((h6.under h2).under h3).ap (h15.cons h16)).test h22)))
    refine h4.solve h26 ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      match k with
      | [] => exact (a).symm
      | x::t => exact (b x t).symm
    rintro rfl
    exact ⟨FlatTables.loseOne.eq_1,FlatTables.loseOne.eq_2⟩
  decide

theorem Gate.q_flip {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) (buses (bundle (buses Clock) (fixedAt Point.{2}))))) e (fun _ _ => @FlatTables.flip) 210 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h3 := h2.list
    let h4 := h3.map h3
    let h5 := e.with h4
    let h6 := h4.here e
    let h7 := Gate.nil h2 h5
    let h10 := h5.with h2
    let h11 := h6.under h2
    let h12 := h2.here h5
    let h14 := h12.cons (Gate.nil h2 h10)
    let h18 := h10.with h2
    let h19 := h18.with h3
    let h23 := (h12.under h2).under h3
    let h25 := (h2.here h10).under h3
    let h26 := h3.here h18
    let h33 := h3.every ((((h11.under h2).under h3).ap (h23.cons (h25.cons h26))).test (h25.cons (h23.cons h26)))
    let h37 := ((h6.ap h7).test h7).and ((h2.every ((h11.ap h14).test h14)).and (h2.every (h2.every h33)))
    refine h4.solve h37 ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b,c⟩
      funext k
      match k with
      | [] => exact (a).symm
      | [x] => exact (b x).symm
      | x::y::t => exact (c x y t).symm
    rintro rfl
    exact ⟨FlatTables.flip.eq_1,FlatTables.flip.eq_2,FlatTables.flip.eq_3⟩
  decide

theorem Gate.q_cycle {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) (buses (bundle (buses Clock) (fixedAt Point.{2}))))) e (fun _ _ => @FlatTables.cycle) 240 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h3 := h2.list
    let h4 := h3.map h3
    let h5 := e.with h4
    let h6 := h4.here e
    let h7 := Gate.nil h2 h5
    let h10 := h5.with h2
    let h11 := h6.under h2
    let h12 := h2.here h5
    let h14 := h12.cons (Gate.nil h2 h10)
    let h18 := h10.with h2
    let h19 := h11.under h2
    let h20 := h12.under h2
    let h21 := h2.here h10
    let h24 := h20.cons (h21.cons (Gate.nil h2 h18))
    let h29 := h18.with h2
    let h30 := h29.with h3
    let h34 := (h20.under h2).under h3
    let h36 := (h21.under h2).under h3
    let h38 := (h2.here h18).under h3
    let h39 := h3.here h29
    let h46 := h36.cons (h38.cons (h34.cons h39))
    let h49 := h2.every (h3.every ((((h19.under h2).under h3).ap (h34.cons (h36.cons (h38.cons h39)))).test h46))
    let h52 := (h2.every (h2.every ((h19.ap h24).test h24))).and (h2.every (h2.every h49))
    refine h4.solve (((h6.ap h7).test h7).and ((h2.every ((h11.ap h14).test h14)).and h52)) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b,c,d⟩
      funext k
      match k with
      | [] => exact (a).symm
      | [x] => exact (b x).symm
      | [x,y] => exact (c x y).symm
      | x::y::z::t => exact (d x y z t).symm
    rintro rfl
    exact ⟨FlatTables.cycle.eq_1,FlatTables.cycle.eq_2,FlatTables.cycle.eq_3,FlatTables.cycle.eq_4⟩
  decide
end
end Harmonics

/- HarmonicsLayers -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_vary {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.vary) 630 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h3 := (Form.num.list).pair Form.point
    let h4 := h3.list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h11 := h10.with h4
    let h17 := (((Form.space.here h8).under h1).under h4).under h3
    let h19 := h3.here h11
    let h29 := ((h1.here h9).under h4).under h3
    let h33 := h19.cons ((h4.here h10).under h3)
    let h34 := (((((((h7.here e).under Form.space).under h1).under h4).under h3).ap h17).ap h29).ap h33
    let h37 := h4.abstract Form.truth (h3.some ((((Gate.q_admissible (h11.with h3)).ap h17).ap h19).and h34))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 h37)))
  decide

theorem Gate.q_remove {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.remove) 655 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h3 := (Form.num.list).pair Form.point
    let h4 := h3.list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h19 := ((((h7.here e).under Form.space).under h1).under h4).ap (((Form.space.here h8).under h1).under h4)
    let h27 := (h19.ap ((h1.here h9).under h4)).ap ((Gate.l_tail (h10.with h4) (h3.fix (by decide))).ap (h4.here h10))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 (h4.abstract Form.truth h27))))
  decide

theorem Gate.q_bypass {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.bypass) 680 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h4 := ((Form.num.list).pair Form.point).list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h19 := ((((h7.here e).under Form.space).under h1).under h4).ap (((Form.space.here h8).under h1).under h4)
    let h26 := (h19.ap ((h1.here h9).under h4)).ap ((Gate.q_loseOne (h10.with h4)).ap (h4.here h10))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 (h4.abstract Form.truth h26))))
  decide

theorem Gate.q_reverseTwo {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.reverseTwo) 705 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h4 := ((Form.num.list).pair Form.point).list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h19 := ((((h7.here e).under Form.space).under h1).under h4).ap (((Form.space.here h8).under h1).under h4)
    let h26 := (h19.ap ((h1.here h9).under h4)).ap ((Gate.q_flip (h10.with h4)).ap (h4.here h10))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 (h4.abstract Form.truth h26))))
  decide

theorem Gate.q_turn {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.turn) 730 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h4 := ((Form.num.list).pair Form.point).list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h19 := ((((h7.here e).under Form.space).under h1).under h4).ap (((Form.space.here h8).under h1).under h4)
    let h26 := (h19.ap ((h1.here h9).under h4)).ap ((Gate.q_cycle (h10.with h4)).ap (h4.here h10))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 (h4.abstract Form.truth h26))))
  decide

theorem Gate.q_changes {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(buses (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))))) e (fun _ _ => @FlatTables.changes) 760 := by
  apply Gate.grow
  · let h12 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h17 := (Gate.q_bypass e).cons ((Gate.q_reverseTwo e).cons ((Gate.q_turn e).cons (Gate.nil (h12.map h12) e)))
    exact ((Gate.q_vary e).cons ((Gate.q_remove e).cons h17))
  decide

theorem Gate.q_update {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag) (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag)))) e (fun _ _ => @FlatTables.update) 990 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h8 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h9 := h8.map Form.truth
    let h10 := h1.with h9
    let h11 := h10.with h8
    let h19 := h8.here h10
    let h20 := ((Gate.q_typing h11).ap ((Gate.q_stages h11).ap (((Form.num.here e).under h9).under h8))).ap h19
    let h22 := (h9.here h1).under h8
    let h24 := h8.map h8
    let h25 := h11.with h24
    let h30 := h24.here h11
    let h32 := h25.with h8
    let h35 := h8.here h25
    let h42 := (((h22.under h24).under h8).ap h35).and (((h19.under h24).under h8).test ((h30.under h8).ap h35))
    let h44 := (((Gate.l_member h25 (h24.fix (by decide))).ap (Gate.q_changes h25)).ap h30).and (h8.some h42)
    let h49 := h9.abstract h9 (h8.abstract Form.truth (h20.or ((h22.ap h19).or (h24.some h44))))
    exact (Form.num.abstract (h9.map h9) h49)
  decide

theorem Gate.q_layers {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag))) e (fun _ _ => @FlatTables.layers) 1160 := by
  apply Gate.grow
  · let h7 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h9 := Form.num.map (h7.map Form.truth)
    let h10 := e.with h9
    let h11 := h9.here e
    let h18 := h10.with Form.num
    let h19 := h11.under Form.num
    let h20 := Form.num.here h10
    let h31 := ((Gate.q_update h18).ap (((Gate.l_add h18).ap h20).ap (Gate.nat 1 h18))).ap (h19.ap h20)
    let h34 := Form.num.every ((h19.ap (h20.succ)).test ((Gate.q_coarse h18).ap h31))
    refine h9.solve (((h11.ap (Gate.nat 0 h10)).test ((Gate.q_coarse h10).ap (Gate.q_beginWith h10))).and h34) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [FlatTables.layers.eq_2,b,← h]
    rintro rfl
    exact ⟨FlatTables.layers.eq_1,FlatTables.layers.eq_2⟩
  decide

theorem Gate.q_selected {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock (fixedAt Bool)) Flag) Flag)) e (fun _ _ => @FlatTables.selected) 1220 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := h1.map Form.truth
    let h3 := e.with h2
    let h5 := (Form.num.list).pair Form.point
    let h9 := Form.space.map (h1.map ((h5.list).map Form.truth))
    let h10 := h3.with h9
    let h18 := h9.here h3
    let h22 := h10.with h1
    let h30 := (((h18.under h1).under Form.space).ap (Form.space.here h22)).ap ((h1.here h10).under Form.space)
    let h34 := h1.abstract Form.truth (Form.space.some (h30.ap (Gate.nil h5 (h22.with Form.space))))
    let h35 := ((h2.here e).under h9).test h34
    let h36 := (((Gate.q_layers h10).ap (((Gate.l_pow h10).ap (Gate.nat 2 h10)).ap (Gate.nat 17 h10))).ap h18).and h35
    exact (h2.abstract Form.truth (h9.some h36))
  decide
end
end Harmonics

/- HarmonicsCases -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_agrees {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires Clock (fixedAt Bool)) (wires (wires Clock (fixedAt Bool)) Flag)))) e (fun _ _ => @Census.agrees) 260 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := Form.num.map Form.bit
    let h3 := h1.with h2
    let h4 := h3.with h2
    let h7 := Form.num.here h4
    let h13 := ((Gate.l_lt (h4.with Form.num)).ap h7).ap ((((Form.num.here e).under h2).under h2).under Form.num)
    let h22 := h13.imp (((((h2.here h1).under h2).under Form.num).ap h7).test (((h2.here h3).under Form.num).ap h7))
    let h25 := h2.map Form.truth
    exact (Form.num.abstract (h2.map h25) (h2.abstract h25 (h2.abstract Form.truth (Form.num.every h22))))
  decide

theorem Gate.q_localTest {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock (fixedAt Bool)) Flag) Flag)) e (fun _ _ => @Census.localTest) 430 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := h1.map Form.truth
    let h3 := e.with h2
    let h4 := h3.with h1
    let h5 := h4.with Form.num
    let h13 := ((h1.here h3).under Form.num).under h1
    let h15 := h1.here h5
    let h20 := (((h2.here e).under h1).under Form.num).under h1
    let h23 := (h20.ap h13).iff (h20.ap h15)
    let h25 := h1.every (((((Gate.q_agrees (h5.with h1)).ap ((Form.num.here h4).under h1)).ap h13).ap h15).imp h23)
    exact (h2.abstract Form.truth (h1.every (Form.num.some h25)))
  decide

theorem Gate.q_switchAt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock (fixedAt Bool)) (wires Clock (wires Clock (fixedAt Bool))))) e (fun _ _ => @Census.switchAt) 180 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h4 := h3.with Form.num
    let h7 := Form.num.here h3
    let h12 := (((h1.here e).under Form.num).under Form.num).ap h7
    let h15 := Form.num.abstract Form.bit ((((Form.num.here h2).under Form.num).test h7).ite (h12.toggle) h12)
    exact (h1.abstract (Form.num.map h1) (Form.num.abstract h1 h15))
  decide

theorem Gate.q_labels {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock (fixedAt Bool)) Flag) (wires (wires Clock (fixedAt Bool)) (wires Clock Flag)))) e (fun _ _ => @Census.labels) 240 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := h1.map Form.truth
    let h3 := e.with h2
    let h4 := h3.with h1
    let h8 := ((h2.here e).under h1).under Form.num
    let h11 := (h1.here h3).under Form.num
    let h18 := ((h8.ap (((Gate.q_switchAt (h4.with Form.num)).ap h11).ap (Form.num.here h4))).iff (h8.ap h11)).neg
    let h20 := Form.num.map Form.truth
    exact (h2.abstract (h1.map h20) (h1.abstract h20 (Form.num.abstract Form.truth h18)))
  decide

theorem Gate.q_realizes {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires Clock (fixedAt Bool)) Flag) Flag) (wires (wires Clock Flag) Flag))) e (fun _ _ => @Census.realizes) 570 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := h1.map Form.truth
    let h3 := h2.map Form.truth
    let h4 := e.with h3
    let h5 := Form.num.map Form.truth
    let h6 := h4.with h5
    let h7 := h6.with h2
    let h8 := h7.with h1
    let h14 := (h2.here h6).under h1
    let h23 := Form.num.here h8
    let h31 := (((Gate.q_labels (h8.with Form.num)).ap (h14.under Form.num)).ap ((h1.here h7).under Form.num)).ap h23
    let h33 := Form.num.every ((((((h5.here h4).under h2).under h1).under Form.num).ap h23).iff h31)
    let h35 := (((((h3.here e).under h5).under h2).under h1).ap h14).and (((Gate.q_localTest h8).ap h14).and h33)
    exact (h3.abstract (h5.map Form.truth) (h5.abstract Form.truth (h2.some (h1.some h35))))
  decide

theorem Gate.q_shattered {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires Clock (fixedAt Bool)) Flag) Flag) (wires Clock Flag))) e (fun _ _ => @Census.shattered) 760 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h3 := (h1.map Form.truth).map Form.truth
    let h4 := e.with h3
    let h5 := h4.with Form.num
    let h6 := Form.num.map Form.num
    let h7 := h5.with h6
    let h8 := h7.with Form.num
    let h10 := Gate.l_lt (h8.with Form.num)
    let h12 := (Form.num.here h7).under Form.num
    let h15 := (Form.num.here h4).under h6
    let h17 := (h15.under Form.num).under Form.num
    let h19 := Form.num.here h8
    let h22 := h6.here h5
    let h24 := (h22.under Form.num).under Form.num
    let h30 := ((h10.ap h19).ap h17).imp (((h24.ap h12).test (h24.ap h19)).imp (h12.test h19))
    let h34 := h7.with h1
    let h35 := Form.num.map Form.truth
    let h36 := h34.with h35
    let h44 := h35.here h34
    let h45 := ((Gate.q_realizes h36).ap (((((h3.here e).under Form.num).under h6).under h1).under h35)).ap h44
    let h46 := h36.with Form.num
    let h48 := Form.num.here h36
    let h65 := ((((h1.here h7).under h35).under Form.num).ap h48).test (Gate.trueBit h46)
    let h66 := ((h44.under Form.num).ap ((((h22.under h1).under h35).under Form.num).ap h48)).iff h65
    let h68 := Form.num.every ((((Gate.l_lt h46).ap h48).ap (((h15.under h1).under h35).under Form.num)).imp h66)
    let h71 := h1.every (h35.some (h45.and h68))
    let h73 := h6.some ((Form.num.every (Form.num.every (((h10.ap h12).ap h17).imp h30))).and h71)
    exact (h3.abstract h35 (Form.num.abstract Form.truth h73))
  decide

theorem Gate.q_maximum {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock Flag)) e (fun _ _ => @FlatTables.maximum) 1370 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h5 := Form.num.here e
    let h7 := h1.with Form.num
    let h11 := Form.num.here h1
    let h17 := (((Gate.l_lt h7).ap (h5.under Form.num)).ap h11).neg
    let h19 := Form.num.every ((((Gate.q_shattered h7).ap (Gate.q_selected h7)).ap h11).imp h17)
    exact (Form.num.abstract Form.truth ((((Gate.q_shattered h1).ap (Gate.q_selected h1)).ap h5).and h19))
  decide
end
end Harmonics

/- HarmonicsSize -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed TreeColors.ninetyThirdEntry FlatTables.maximum

theorem Gate.thirdSize (e : Desk I) :
    Gate (F:=Clock) e (fun _ _ => TreeColors.ninetyThirdEntry) 1374 := by
  let d := Form.num
  have g := Gate.q_maximum (e.with d)
  apply Gate.grow
  · exact d.solve (g.ap (d.here e)) (fun _ _ _ => FlatTables.decides _)
  decide
end
end Harmonics

/- ChimeDelay -/
namespace Chime
open TreeColors
noncomputable section

def twice (p : Nat → Nat) (x) := p (p x)

def run (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (run f x n)

def promote (p : Nat → Nat) (x : Nat) := run p x (p x)

def advance (T : (Nat → Nat) → Nat → Nat) (p : Nat → Nat) : Nat → Nat → Nat
  | 0 => p
  | n+1 => T (advance T p n)

def first (p : Nat → Nat) (x : Nat) :=
  advance promote p (p x) x

def second (p : Nat → Nat) (x : Nat) :=
  advance first p (first p x) x

def height (p : Nat → Nat) (x : Nat) := p (second (twice p) x + 2)

def tone (M : Type 2) (i : Nat) :=
  ∃ p, Harmonics.traceOf M p ∧ i = height p ninetyThirdEntry

def rhythm (M : Type 2) (i : Nat) :=
  ∃ p, Harmonics.traceOf M p ∧ ∃ j,
    i = height p ninetyThirdEntry + (height p ninetyThirdEntry + 1) * j

def delay := height Kinetic.pulse ninetyThirdEntry

theorem heard (i) : (∃ M, tone M i) ↔ i = delay := by
  constructor
  · rintro ⟨M,p,u,rfl⟩
    rw [← (Harmonics.traceExactly _).mp ⟨M,u⟩]
    rfl
  rintro rfl
  obtain ⟨M,u⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨M,_,u,rfl⟩

theorem repeated (i) : (∃ M, rhythm M i) ↔ i % (delay+1) = delay := by
  constructor
  · rintro ⟨M,p,u,j,rfl⟩
    rw [← (Harmonics.traceExactly _).mp ⟨M,u⟩]
    change (delay + (delay+1) * j) % (delay+1) = delay
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
  intro h
  obtain ⟨M,u⟩ := (Harmonics.traceExactly _).mpr rfl
  have v := Nat.mod_add_div i (delay+1)
  rw [h] at v
  exact ⟨M,_,u,_,v.symm⟩
end
end Chime

/- HarmonicsDelays -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_twice {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.twice) 50 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h5.ap (Form.num.here h2)))))
  decide

theorem Gate.q_run {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock (wires Clock Clock)))) e (fun _ _ => @Chime.run) 160 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h3 := h1.map (Form.num.map h1)
    let h4 := e.with h3
    let h5 := h4.with h1
    let h6 := h5.with Form.num
    let h9 := ((h3.here e).under h1).under Form.num
    let h11 := (h1.here h4).under Form.num
    let h13 := Form.num.here h5
    let h20 := h6.with Form.num
    let h22 := h11.under Form.num
    let h25 := ((h9.under Form.num).ap h22).ap (h13.under Form.num)
    let h26 := Form.num.here h6
    let h34 := h1.every (Form.num.every (Form.num.every ((h25.ap (h26.succ)).test (h22.ap (h25.ap h26)))))
    refine h3.solve ((h1.every (Form.num.every ((((h9.ap h11).ap h13).ap (Gate.nat 0 h6)).test h13))).and h34) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Chime.run.eq_2,b,← h]
    rintro rfl
    exact ⟨Chime.run.eq_1,Chime.run.eq_2⟩
  decide

theorem Gate.q_advance {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock (wires Clock Clock))))) e (fun _ _ => @Chime.advance) 190 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h5 := h2.map (h1.map (Form.num.map h1))
    let h6 := e.with h5
    let h7 := h6.with h2
    let h8 := h7.with h1
    let h11 := ((h5.here e).under h2).under h1
    let h13 := (h2.here h6).under h1
    let h15 := h1.here h7
    let h22 := h8.with Form.num
    let h24 := h13.under Form.num
    let h27 := ((h11.under Form.num).ap h24).ap (h15.under Form.num)
    let h28 := Form.num.here h8
    let h36 := h2.every (h1.every (Form.num.every ((h27.ap (h28.succ)).test (h24.ap (h27.ap h28)))))
    refine h5.solve ((h2.every (h1.every ((((h11.ap h13).ap h15).ap (Gate.nat 0 h8)).test h15))).and h36) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Chime.advance.eq_2,b,← h]
    rintro rfl
    exact ⟨Chime.advance.eq_1,Chime.advance.eq_2⟩
  decide

theorem Gate.q_promote {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.promote) 235 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h6 := (h1.here e).under Form.num
    let h8 := Form.num.here h2
    let h12 := Form.num.abstract Form.num ((((Gate.q_run (h2.with Form.num)).ap h6).ap h8).ap (h6.ap h8))
    exact (h1.abstract h1 h12)
  decide

theorem Gate.q_first {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.first) 305 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h8 := (h1.here e).under Form.num
    let h10 := Form.num.here h2
    let h13 := ((((Gate.q_advance h3).ap (Gate.q_promote h3)).ap h8).ap (h8.ap h10)).ap h10
    exact (h1.abstract h1 (Form.num.abstract Form.num h13))
  decide

theorem Gate.q_second {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.second) 375 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := Gate.q_first h3
    let h8 := (h1.here e).under Form.num
    let h11 := Form.num.here h2
    let h15 := Form.num.abstract Form.num (((((Gate.q_advance h3).ap h5).ap h8).ap ((h5.ap h8).ap h11)).ap h11)
    exact (h1.abstract h1 h15)
  decide

theorem Gate.q_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.height) 445 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h14 := Gate.nat 2 h3
    let h15 := ((Gate.l_add h3).ap (((Gate.q_second h3).ap ((Gate.q_twice h3).ap h5)).ap (Form.num.here h2))).ap h14
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap h15)))
  decide

theorem Gate.q_tone {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock Flag)) e (fun Y _ => @Chime.tone Y) 2900 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := Form.num.map Form.num
    let h3 := h1.with h2
    let h5 := h2.here h1
    let h13 := ((Form.num.here e).under h2).test (((Gate.q_height h3).ap h5).ap (Gate.thirdSize h3))
    exact (Form.num.abstract Form.truth (h2.some (((Gate.l_traceOf h3).ap h5).and h13)))
  decide

theorem Gate.q_rhythm {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock Flag)) e (fun Y _ => @Chime.rhythm Y) 2900 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := Form.num.map Form.num
    let h3 := h1.with h2
    let h5 := h2.here h1
    let h7 := h3.with Form.num
    let h17 := (Gate.l_add h7).ap (((Gate.q_height h7).ap (h5.under Form.num)).ap (Gate.thirdSize h7))
    let h24 := h17.ap (((Gate.l_mul h7).ap (h17.ap (Gate.nat 1 h7))).ap (Form.num.here h3))
    let h26 := Form.num.some ((((Form.num.here e).under h2).under Form.num).test h24)
    exact (Form.num.abstract Form.truth (h2.some (((Gate.l_traceOf h3).ap h5).and h26)))
  decide
end
end Harmonics

/- HarmonicsPerformed -/
namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}
set_option maxRecDepth 4096
attribute [local irreducible] Form Desk.with rack

def desk : Desk Clock := ⟨0,Form.num⟩

theorem recorded {b : Type 2 → Nat → Prop} {p : Stream}
    (h : Gate (F:=wires Clock Flag) desk (fun Y _ => b Y) 2900)
    (e : ∀ i, (∃ Y, b Y i) ↔ p i = true) : bank p := by
  have f := (h Form.num).ap Form.num.self
  have a := f.grow (m:=limit) (by decide)
  refine ⟨fun Y i => ULift.up (b Y i.down),a,?_⟩
  funext i
  unfold output
  by_cases h' : p i = true
  · exact h'.trans (decide_eq_true ((e i).mpr h')).symm
  have z : ¬ ∃ Y, b Y i := fun t => h' ((e i).mp t)
  exact (Bool.eq_false_iff.mpr h').trans (decide_eq_false z).symm

theorem twoDelays : bank (pulse Chime.delay) ∧ bank (train Chime.delay) := by
  constructor
  · exact recorded (Gate.q_tone desk) (fun i => (Chime.heard i).trans (by simp [pulse]))
  exact recorded (Gate.q_rhythm desk) (fun i => (Chime.repeated i).trans (by simp [train]))

theorem periodCost : 2 * (Chime.delay + 1) ≤ demand :=
  requires finiteBank twoDelays.1 twoDelays.2
end
end Harmonics

/- ChimeHierarchy -/
namespace Chime
open TreeColors
noncomputable section

def fast (g : Rate) := ∀ x, 256 ≤ x → 2*x < g x

def rising (T : Rate → Rate) := ∀ g, fast g → ∀ x, 256 ≤ x → 2*g x < T g x

def under (p q : Rate) := ∀ x y, 256 ≤ x → x ≤ y → p x ≤ q y

def lifts (T : Rate → Rate) :=
  ∀ p q, fast p → fast q → under p q → under (T p) (T q)
variable {p q : Rate} {T : Rate → Rate} {x y m n : Nat}

theorem runUp (s : fast p) (h : 256 ≤ x) (i) : x ≤ run p x i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have u := s _ (Nat.le_trans h ih)
    rw [run]
    omega

theorem runMore (s : fast p) (h : 256 ≤ x) (w : n ≤ m) :
    run p x n ≤ run p x m := by
  induction w with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    have u := s _ (Nat.le_trans h (runUp s h i))
    rw [run]
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (Nat.le_of_lt u))

theorem promoRises : rising promote := by
  intro p s x h
  have e := s x h
  have a : 2*p x < run p x 2 := s _ (by change 256 ≤ p x; omega)
  exact Nat.lt_of_lt_of_le a (runMore s h (by omega : 2 ≤ p x))

theorem promoLifts : lifts promote := by
  intro p q s t e x y h g
  have v (i) : run p x i ≤ run q y i := by
    induction i with
    | zero => exact g
    | succ i ih => exact e _ _ (Nat.le_trans h (runUp s h i)) ih
  exact Nat.le_trans (v _) (runMore t (Nat.le_trans h g) (e _ _ h g))

theorem rising.preserves (u : rising T) (s : fast p) : fast (T p) := by
  intro x h
  have := s x h
  have := u p s x h
  omega

theorem rising.repeated (u : rising T) (s : fast p) (i) : fast (advance T p i) := by
  induction i with
  | zero => exact s
  | succ _ ih => exact u.preserves ih

theorem rising.monotone (u : rising T) (s : fast p) (h : 256 ≤ x) (w : n ≤ m) :
    advance T p n x ≤ advance T p m x := by
  induction w with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    have a := u _ (u.repeated s i) x h
    rw [advance]
    omega

theorem rising.atLeast (u : rising T) (s : fast p) (h : 256 ≤ x) (w : 1 ≤ n) :
    2*p x < advance T p n x :=
  Nat.lt_of_lt_of_le (u p s x h) (u.monotone s h w)

theorem lifts.repeated (l : lifts T) (u : rising T) (s : fast p) (t : fast q)
    (e : under p q) (w : n ≤ m) :
    under (advance T p n) (advance T q m) := by
  have v (i) : under (advance T p i) (advance T q i) := by
    induction i with
    | zero => exact e
    | succ i ih => exact l _ _ (u.repeated s i) (u.repeated t i) ih
  intro x y h g
  exact Nat.le_trans (v n x y h g) (u.monotone t (Nat.le_trans h g) w)

theorem firstRises : rising first := by
  intro p s x h
  have := s x h
  exact promoRises.atLeast s h (by omega : 1 ≤ p x)

theorem firstLifts : lifts first := by
  intro p q s t e x y h g
  exact (promoLifts.repeated promoRises s t e (e _ _ h g)) _ _ h g

theorem secondRises : rising second := by
  intro p s x h
  have := firstRises.preserves s x h
  exact firstRises.atLeast s h (by omega : 1 ≤ first p x)

theorem secondLifts : lifts second := by
  intro p q s t e x y h g
  exact (firstLifts.repeated firstRises s t e (firstLifts p q s t e _ _ h g)) _ _ h g
end
end Chime

/- ChimeCosts -/
namespace Chime
open TreeColors
noncomputable section
open ArrowRows Summit
attribute [local irreducible] Summit.count rank92 ArrowRows.step repeatOp PlotScale.unit
    Kinetic.pulse Kinetic.heat Kinetic.capacitor

theorem ticks (k) : k ≤ Kinetic.pulse k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.lt_of_le_of_lt ih (Kinetic.clock k)

theorem clockLead {x} (h : 256 ≤ x) : 3*x+2 < Kinetic.pulse x := by
  cases x with
  | zero => omega
  | succ y =>
    have v := ticks y
    have a := Nat.mul_le_mul_right (Kinetic.pulse y) (by omega : 4 ≤ Kinetic.pulse y)
    have t := squareBound (Kinetic.pulse y) (by omega)
    have q := Kinetic.gain y
    omega

theorem clockFast : fast (twice Kinetic.pulse) := by
  intro x h
  have u := clockLead h
  unfold twice
  exact Nat.lt_of_lt_of_le (by omega) (ticks _)

theorem repeatCost {x} (h : 256 ≤ x) (i : Nat) :
    fits (repeatOp (step (Summit.count rank92)) i x) (Kinetic.pulse (x+2*i)) := by
  induction i with
  | zero =>
    rw [repeatOp,Nat.mul_zero,Nat.add_zero]
    exact ⟨h,ticks x⟩
  | succ i ih =>
    rw [repeatOp,Nat.mul_succ,← Nat.add_assoc]
    exact affordableRow ih (by omega)

theorem report {x r k} (a : 4 ≤ k) (u : r ≤ Kinetic.pulse k) (v : x ≤ Kinetic.pulse k) :
    2^(step (Altitude.scale r) x) < Kinetic.pulse (k+2) :=
  Nat.lt_of_lt_of_le (Kinetic.upperBulbs r x) (Kinetic.window a u v)

theorem catches : under (step (Summit.count rank93)) (twice Kinetic.pulse) := by
  intro x y h g
  have r := repeatCost h x
  have u : rank93 x ≤ Kinetic.pulse (x+2*x) := r.2
  have v := Nat.le_trans (ticks x) (Kinetic.charged (Nat.le_add_right x (2*x)))
  have z := report (by omega) u v
  have t := clockLead (Nat.le_trans h g)
  have a := Nat.le_trans (Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self z))
    (Kinetic.charged (show x+2*x+2 ≤ Kinetic.pulse y from by omega))
  unfold step at a ⊢
  rw [Summit.count]
  exact a

theorem rowSpeed (a : Rate) : fast (step (Summit.count a)) := fun _ => rowDoubles a

theorem winsAt {x} (w : fits x ninetyThirdEntry) :
    2^(step (Summit.count (second (step (Summit.count rank93)))) x) < delay := by
  have hi := secondLifts _ _ (rowSpeed rank93) clockFast catches _ _ w.1 w.2
  have sz := secondRises.preserves (rowSpeed rank93) x w.1
  have a := Nat.le_trans hi (ticks _)
  have h := w.1
  have u := report (by omega) a (Nat.le_trans (show x ≤ _ from Nat.le_trans
    (Nat.le_mul_of_pos_left x (by decide : 0 < 2)) (Nat.le_of_lt sz)) a)
  unfold step at u ⊢
  rw [Summit.count]
  exact u
end
end Chime

/- ChimeVictory -/
namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetyFourthOptimal :
    Harmonics.score Harmonics.bank ninetyFourthEntry ∧
    ∀ j, Harmonics.score Harmonics.bank j → ninetyFourthEntry ≤ j :=
  Harmonics.minimum

theorem ninetyFourthSolo (d) :
    Harmonics.order (fun p => p = Harmonics.pulse d) = d + 1 ∧
    Harmonics.order (fun p => p = Harmonics.train d) = d + 1 :=
  Harmonics.singles d

theorem ninetyFourthPair (d) : Harmonics.order (Harmonics.duo d) = 2 * (d+1) :=
  Harmonics.duetExact d

theorem ninetyFourthTranslation : FlatTables.selected = Census.panel := FlatTables.selection

theorem ninetyFourthIdentification (n) : FlatTables.maximum n ↔ ninetyThirdEntry = n :=
  FlatTables.decides n

theorem ninetyFourthClock (p) : (∃ M, Harmonics.traceOf M p) ↔ Kinetic.pulse = p :=
  Harmonics.traceExactly p

theorem ninetyFourthResponses :
    Harmonics.bank (Harmonics.pulse Chime.delay) ∧ Harmonics.bank (Harmonics.train Chime.delay) :=
  Harmonics.twoDelays

theorem ninetyFourthDelay : 2 * (Chime.delay+1) ≤ ninetyFourthEntry :=
  Harmonics.periodCost
namespace Summit

def rank94 := Chime.second (step (count rank93))

theorem measured94 {x} (w : fits x ninetyThirdEntry) :
    2^(step (count rank94) x) < Chime.delay := Chime.winsAt w

theorem transfer94 {x} (w : fits x ninetyThirdEntry) :
    fits (step (count rank94) x) ninetyFourthEntry ∧
    step (count rank94) x < ninetyFourthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured94 w)
  have h := ninetyFourthDelay
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank94 w.1)
  have y : step (count rank94) x < ninetyFourthEntry := by omega
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt y⟩,y⟩
end Summit
namespace PlotScale

theorem ninetyFourthJump :
    repeatOp unit (Summit.count Summit.rank94 ninetyThirdEntry) ninetyThirdEntry < ninetyFourthEntry :=
  (Summit.transfer94 ⟨ninetyThirdLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyFourthWins : ninetyThirdEntry < ninetyFourthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyThirdLarge))
    (Fresh.single ninetyThirdLarge PlotScale.ninetyFourthJump)

theorem ninetyFourthLarge : 256 ≤ ninetyFourthEntry :=
  Nat.le_trans ninetyThirdLarge (Nat.le_of_lt ninetyFourthWins)
end
end TreeColors
