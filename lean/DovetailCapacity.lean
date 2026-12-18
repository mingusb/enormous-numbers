import DovetailMedia
import DovetailRounds

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! A fixed finite set of allocation scripts. An instruction reads and
writes the local stack of its own script, never a competing script.
Each script receives a 32-bit address space. An empty or ill-typed
answer reserves no extra room. -/

open Fusion.Dot

def keys : List Index :=
  [ULift.{8} Unit,ULift.{8} Empty,Count,Mark,ULift.{8} Bool,ULift.{8} Int]

def numerals : List Message :=
  [point (port0.send ()),point (port0.send true),point (port0.send false),
   point (port0.send 0),point (port0.send 1),point (port0.send True),
   point (port0.send False),send1 port0 port0 Nat.succ,send1 port0 port0 Nat.pred,
   send2 port0 Nat.add,send2 port0 Nat.mul,send2 port0 Nat.sub,
   send2 port0 Nat.div,send2 port0 Nat.mod,send2 port0 Nat.pow,
   send2 port0 (min : Nat → Nat → Nat),send2 port0 (max : Nat → Nat → Nat),
   send2 port0 (fun a b : Nat => a < b),send2 port0 (fun a b : Nat => a ≤ b),
   send1 port0 port0 (fun p : Prop => decide p),
   point (fun i : Count => (List.range i.down).map (fun x => ULift.up.{8} x))] ++
  seed.low.map (fun A => send1 port0 port1 (@bundle A))

def samples : List Tagged.{0} :=
  [bundle (),bundle true,bundle false,bundle True,bundle False,
   bundle 0,bundle 1,bundle ([] : List Nat)]

def spaces : List Tagged.{1} :=
  [bundle Unit,bundle Bool,bundle Nat,bundle Int,bundle Prop,bundle Empty]

def devices : List Op :=
  (keys.map fun k => post.{9} k) ++ broadcasts numerals ++
  broadcasts (samples.map fun x => point (port1.send x)) ++
  broadcasts (spaces.map fun x => point (port2.send x)) ++ broadcasts bands.flatten

def operations (p : Pool) := dictionary p ++ arithmetic ++ ports ++ containers ++ devices

def level : Nat := 32
def depth : Nat := 2^level
def alphabet := operations (pools level)

def execute (l : List Op) (s : Stack) := l.foldl (fun a op => op a) s

def request (l : List Op) :=
  match execute l [] with
  | [] => 0
  | f :: _ => if h : ∃ n : Nat, tag.{0} n = f [] then choose h else 0

def pages := words alphabet depth

def allocation (l : List (List Op)) := 1 + (l.map request).sum

def width := allocation pages

end
end Dovetail.Code
