import ParityFusion

namespace Parity
open Classical
noncomputable section

open Caucus (Dossier Form Page Field)

def channel.{i} (s : Stereo.{i}) : Page.{i} :=
  ⟨box (s false).atNow,box (s true).atNow,(s false).dst,(s false).arrow,
    (s false).earlier,fun b => (s b).extra⟩

def stereo.{i} (p : Page.{i}) : Stereo.{i}
  | false => ⟨p.owner.1,p.target,p.owner.2,p.archive,p.send,p.keys false⟩
  | true => ⟨p.other.1,p.other.1,p.other.2,[],id,p.keys true⟩

@[simp] theorem replay {p : Page.{u}} : channel (stereo p) = p := by
  obtain ⟨x,y,t,f,a,b⟩ := p
  have e : (fun i => (stereo (Page.mk x y t f a b) i).extra) = b := by
    funext i
    cases i <;> rfl
  unfold channel
  rw [e]
  rfl

def decode (s : Sample) : Form :=
  ⟨fun v => realize (s.key v),s.count,channel s.u,channel s.v,channel s.w,channel s.z⟩

def feed (p : Form) : Sample :=
  ⟨fun v => repr (p.name v),p.balance,stereo p.a,stereo p.b,stereo p.c,stereo p.d⟩

@[simp] theorem reproduce (p) : decode (feed p) = p := by
  simp only [decode,feed,replay,realized]

def covers (l : List Field) (u : List Probe) :=
  ∀ f ∈ l, ∃ g ∈ u, ∀ s : Sample, realize (g s) = f (decode s)

def indexProbe {A : Type u} (a : A → List Key) (s : Sample → A) (i : Nat) : Probe :=
  fun y => ((a (s y))[i]?).getD (natKey 0)

theorem rearrange {A : Type u} {l : List Field} {a : A → List Key} {n} {s}
    (indices : List Nat) (valid : ∀ i ∈ indices, i < n)
    (e : l.map (fun f x => f (decode x)) =
      indices.map (fun i x => realize (indexProbe a s i x))) :
    covers l (probes a n s) := by
  intro f u
  have m : (fun x => f (decode x)) ∈ indices.map (fun i x => realize (indexProbe a s i x)) := by
    rw [← e]
    exact List.mem_map_of_mem u
  obtain ⟨i,b,h⟩ := List.mem_map.mp m
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr (valid _ b),rfl⟩,congrFun h⟩

theorem covers.sum {a b c} (p : covers a c) (q : covers b c) : covers (a++b) c := by
  intro f e
  rcases List.mem_append.mp e with u|u
  · exact p _ u
  exact q _ u

theorem covers.sub {a b c} (p : covers a b) (h : b ⊆ c) : covers a c := by
  intro f u
  obtain ⟨g,v,w⟩ := p f u
  exact ⟨g,h v,w⟩

end
end Parity
