import TicketsSky

namespace Tickets
open Classical
noncomputable section

theorem level0 : observed Bindery.level0 := by
  unfold Bindery.level0
  refine .both ?_ (lifts.{0,3} onto0 given0 Bindery.spot3 Bindery.tag3 (by
    rw [glyphAt3,kindAt3]
    exact slot0.right))
  refine .both ?_ (lifts.{0,2} onto0 given0 Bindery.spot2 Bindery.tag2 (by
    rw [glyphAt2,kindAt2]
    exact slot0.left.right))
  refine .both ?_ (lifts.{0,1} onto0 given0 Bindery.spot1 Bindery.tag1 (by
    rw [glyphAt1,kindAt1]
    exact slot0.left.left.right))
  refine .both ?_ (lifts.{0,0} onto0 given0 Bindery.spot0 Bindery.tag0 (by
    rw [glyphAt0,kindAt0]
    exact slot0.left.left.left.right))
  exact data onto0 given0

theorem level1 : observed Bindery.level1 := by
  unfold Bindery.level1
  refine .both ?_ (lifts.{1,3} onto1 given1 Bindery.spot3 Bindery.tag3 (by
    rw [glyphAt3,kindAt3]
    exact slot1.right))
  refine .both ?_ (lifts.{1,2} onto1 given1 Bindery.spot2 Bindery.tag2 (by
    rw [glyphAt2,kindAt2]
    exact slot1.left.right))
  refine .both ?_ (lifts.{1,1} onto1 given1 Bindery.spot1 Bindery.tag1 (by
    rw [glyphAt1,kindAt1]
    exact slot1.left.left.right))
  exact data onto1 given1

theorem level2 : observed Bindery.level2 := by
  unfold Bindery.level2
  refine .both ?_ (lifts.{2,3} onto2 given2 Bindery.spot3 Bindery.tag3 (by
    rw [glyphAt3,kindAt3]
    exact slot2.right))
  refine .both ?_ (lifts.{2,2} onto2 given2 Bindery.spot2 Bindery.tag2 (by
    rw [glyphAt2,kindAt2]
    exact slot2.left.right))
  exact data onto2 given2

theorem level3 : observed Bindery.level3 := by
  unfold Bindery.level3
  refine .both ?_ (lifts.{3,3} onto3 given3 Bindery.spot3 Bindery.tag3 (by
    rw [glyphAt3,kindAt3]
    exact slot3.right))
  exact data onto3 given3
end
end Tickets
