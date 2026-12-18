import ClockReadyRoots
import ClockReadyOne0
import ClockReadyTwo00

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

theorem list0 {m : Nat} {A : Type 0} (ha : Known.{16,2} palette A m) :
    Known.{16,2} palette (List A) (m+1) :=
  makeApp.{16,2,2,_} (Y:=fun _ _ => Type 0) (f:=fun _ => @List.{0}) (x:=fun _ => A)
    app2_2 ((l0_1.up (Nat.zero_le m)).use _)
    ((l0_1.up (Nat.zero_le m)).use _) ((l2_0.up (Nat.zero_le m)).use _) (ha.use id)

theorem prepared0 {m} {xs} (p : Prepared0 xs m) :
    Prepared0 (xs ++ xs.map List) (m+1) := by
  intro X hx
  rcases List.mem_append.mp hx with h|h
  · exact Known.up (p X h) (Nat.le_succ _)
  · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp h
    exact list0 (p A ha)

theorem extend0 {l r n} (hl : Prepared0 l n) (hr : Prepared0 r n) :
    Prepared0 (l ++ r) n := fun X h => (List.mem_append.mp h).elim (hl X) (hr X)

theorem arrows00 {m} {xs ys} (px : Prepared0 xs m) (py : Prepared0 ys m) :
    Prepared0 (arrowsAt xs ys) (m+1) := by
  intro Z hz
  obtain ⟨X,hx,r⟩ := List.mem_flatMap.mp hz
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp r
  exact makeSort.{16,1,1,_} (X:=fun _ => X) (Y:=fun _ _ => Y)
    pi1_1 ((px X hx).use id) ((py Y hy).use _)

theorem arrows09 {m} {xs ys} (px : Prepared0 xs m) (py : Prepared9 ys m) :
    Prepared9 (arrowsAt xs ys) (m+1) := by
  intro Z hz
  obtain ⟨X,hx,r⟩ := List.mem_flatMap.mp hz
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp r
  exact makeSort.{16,1,10,_} (X:=fun _ => X) (Y:=fun _ _ => Y)
    pi1_10 ((px X hx).use id) ((py Y hy).use _)

theorem list9 {m : Nat} {A : Type 9} (ha : Known.{16,11} palette A m) :
    Known.{16,11} palette (List A) (m+1) :=
  makeApp.{16,11,11,_} (Y:=fun _ _ => Type 9) (f:=fun _ => @List.{9}) (x:=fun _ => A)
    app11_11 ((l0_10.up (Nat.zero_le m)).use _)
    ((l0_10.up (Nat.zero_le m)).use _) ((l11_0.up (Nat.zero_le m)).use _) (ha.use id)

theorem prepared9 {m} {xs} (p : Prepared9 xs m) :
    Prepared9 (xs ++ xs.map List) (m+1) := by
  intro X hx
  rcases List.mem_append.mp hx with h|h
  · exact Known.up (p X h) (Nat.le_succ _)
  · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp h
    exact list9 (p A ha)

theorem extend9 {l r n} (hl : Prepared9 l n) (hr : Prepared9 r n) :
    Prepared9 (l ++ r) n := fun X h => (List.mem_append.mp h).elim (hl X) (hr X)

theorem arrows90 {m} {xs ys} (px : Prepared9 xs m) (py : Prepared0 ys m) :
    Prepared9 (arrowsAt xs ys) (m+1) := by
  intro Z hz
  obtain ⟨X,hx,r⟩ := List.mem_flatMap.mp hz
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp r
  exact makeSort.{16,10,1,_} (X:=fun _ => X) (Y:=fun _ _ => Y)
    pi10_1 ((px X hx).use id) ((py Y hy).use _)

theorem arrows99 {m} {xs ys} (px : Prepared9 xs m) (py : Prepared9 ys m) :
    Prepared9 (arrowsAt xs ys) (m+1) := by
  intro Z hz
  obtain ⟨X,hx,r⟩ := List.mem_flatMap.mp hz
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp r
  exact makeSort.{16,10,10,_} (X:=fun _ => X) (Y:=fun _ _ => Y)
    pi10_10 ((px X hx).use id) ((py Y hy).use _)

theorem formation (i : Nat) :
    Prepared0 (pools i).low (16+i) ∧ Prepared9 (pools i).high (16+i) := by
  induction i with
  | zero => exact ⟨readysmallTypes, readybigTypes⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih
    exact ⟨extend0 (prepared0 a) (arrows00 a a),
      extend9 (extend9 (extend9 (prepared9 b) (arrows09 a b)) (arrows90 b a)) (arrows99 b b)⟩

theorem inDictionary {r : Nat} (p : Pool) (a : Prepared0 p.low (r+96)) (b : Prepared9 p.high (r+96)) :
    Checked r (dictionary p) := by
  have fetchOK : Safe r fetch := fun h =>
    addTop (a:=fun e => e.headD .dead) h (Powered.up (w:=fun e => e.headD .dead) poweredFetch (Nat.zero_le _))
  have shiftOK : Safe r shift := by
    apply safeUnary
    intro w n h
    exact Powered.up (w:=fun e => w e.tail) (poweredShift (w:=w) h) (Nat.le_add_right _ _)
  have neutral : Safe r id := fun h => preserve h
  have initial : Checked r [id,fetch,shift] :=
    takeOne neutral (takeOne fetchOK (takeOne shiftOK noCards))
  have low := multiple (l:=p.low) (f:=fun A => oneSort.{0} A) fun A h => readyone0 (a A h)
  have high := multiple (l:=p.high) (f:=fun A => oneSort.{9} A) fun A h => readyone9 (b A h)
  unfold dictionary twoBanks
  repeat' apply joinSets
  · exact initial
  · exact low
  · exact high
  · exact multiple fun A x => multiple fun B y => readytwo00 (a A x) (a B y)
  · exact multiple fun A x => multiple fun B y => readytwo09 (a A x) (b B y)
  · exact multiple fun A x => multiple fun B y => readytwo90 (b A x) (a B y)
  · exact multiple fun A x => multiple fun B y => readytwo99 (b A x) (b B y)

theorem safeAt (i r : Nat) (h : 16+i ≤ r+96) : Checked r (operations (pools i)) := by
  obtain ⟨a,b⟩ := formation i
  have d := inDictionary (r:=r) (pools i) (fun A g => (a A g).up h)
    (fun A g => (b A g).up h)
  exact joinSets (joinSets (joinSets (joinSets d (stocked arithmeticStock))
    (stocked portsStock)) (stocked containersStock)) (stocked devicesStock)

theorem allSafe : Checked 0 alphabet := safeAt level 0 (by decide)

end
end ReturnLaw.Transfer
