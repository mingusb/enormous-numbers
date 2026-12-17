import HarmonicsParts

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
