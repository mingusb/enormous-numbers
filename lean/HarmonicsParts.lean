import HarmonicsBoxes

/-! The fixed components act on binary values, clock ticks and spaces.
Points remember their own spaces, so an arrow or list stored at this
interface can be probed without assuming any of the wire types to be finite. -/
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
