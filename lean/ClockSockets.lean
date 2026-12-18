import ClockInputs

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

namespace Chart

theorem app0_1 : feedGate.{16,0,1} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,1}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app0_2 : feedGate.{16,0,2} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,2}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app0_3 : feedGate.{16,0,3} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,3}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app0_4 : feedGate.{16,0,4} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,4}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app0_5 : feedGate.{16,0,5} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,5}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app0_6 : feedGate.{16,0,6} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,6}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app0_7 : feedGate.{16,0,7} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,7}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app0_8 : feedGate.{16,0,8} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,8}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app0_9 : feedGate.{16,0,9} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,9}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app10_1 : feedGate.{16,10,1} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,1}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app10_10 : feedGate.{16,10,10} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,10}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app10_11 : feedGate.{16,10,11} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,11}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app10_9 : feedGate.{16,10,9} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app11_10 : feedGate.{16,11,10} ∈ palette.gates :=
  socket (r:=row.{11}) (l:=trio.{11,10}) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_1 : feedGate.{16,1,1} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,1}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_10 : feedGate.{16,1,10} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,10}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_2 : feedGate.{16,1,2} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,2}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_3 : feedGate.{16,1,3} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,3}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_4 : feedGate.{16,1,4} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,4}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_5 : feedGate.{16,1,5} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,5}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_6 : feedGate.{16,1,6} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,6}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_7 : feedGate.{16,1,7} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,7}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_8 : feedGate.{16,1,8} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,8}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app1_9 : feedGate.{16,1,9} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,9}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_1 : feedGate.{16,2,1} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_10 : feedGate.{16,2,10} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,10}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_2 : feedGate.{16,2,2} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,2}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_3 : feedGate.{16,2,3} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,3}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_4 : feedGate.{16,2,4} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,4}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_5 : feedGate.{16,2,5} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,5}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_6 : feedGate.{16,2,6} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,6}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_7 : feedGate.{16,2,7} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,7}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_8 : feedGate.{16,2,8} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,8}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app2_9 : feedGate.{16,2,9} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,9}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_1 : feedGate.{16,3,1} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,1}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_10 : feedGate.{16,3,10} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,10}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_2 : feedGate.{16,3,2} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_3 : feedGate.{16,3,3} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,3}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_4 : feedGate.{16,3,4} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,4}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_5 : feedGate.{16,3,5} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,5}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_6 : feedGate.{16,3,6} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,6}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_7 : feedGate.{16,3,7} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,7}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_8 : feedGate.{16,3,8} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,8}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app3_9 : feedGate.{16,3,9} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,9}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app4_1 : feedGate.{16,4,1} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,1}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app4_10 : feedGate.{16,4,10} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,10}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app4_3 : feedGate.{16,4,3} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app4_4 : feedGate.{16,4,4} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,4}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app4_5 : feedGate.{16,4,5} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,5}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app4_6 : feedGate.{16,4,6} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,6}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app4_7 : feedGate.{16,4,7} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,7}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app4_8 : feedGate.{16,4,8} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,8}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app4_9 : feedGate.{16,4,9} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,9}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app5_1 : feedGate.{16,5,1} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,1}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app5_10 : feedGate.{16,5,10} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,10}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app5_4 : feedGate.{16,5,4} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app5_5 : feedGate.{16,5,5} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,5}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app5_6 : feedGate.{16,5,6} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,6}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app5_7 : feedGate.{16,5,7} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,7}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app5_8 : feedGate.{16,5,8} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,8}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app5_9 : feedGate.{16,5,9} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,9}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app6_1 : feedGate.{16,6,1} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,1}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app6_10 : feedGate.{16,6,10} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,10}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app6_5 : feedGate.{16,6,5} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app6_6 : feedGate.{16,6,6} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,6}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app6_7 : feedGate.{16,6,7} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,7}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app6_8 : feedGate.{16,6,8} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,8}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app6_9 : feedGate.{16,6,9} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,9}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app7_1 : feedGate.{16,7,1} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,1}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app7_10 : feedGate.{16,7,10} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,10}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app7_6 : feedGate.{16,7,6} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app7_7 : feedGate.{16,7,7} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,7}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app7_8 : feedGate.{16,7,8} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,8}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app7_9 : feedGate.{16,7,9} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,9}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app8_1 : feedGate.{16,8,1} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,1}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app8_10 : feedGate.{16,8,10} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,10}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app8_7 : feedGate.{16,8,7} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app8_8 : feedGate.{16,8,8} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app8_9 : feedGate.{16,8,9} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,9}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_1 : feedGate.{16,9,1} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,1}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_10 : feedGate.{16,9,10} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,10}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_2 : feedGate.{16,9,2} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,2}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_3 : feedGate.{16,9,3} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,3}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_4 : feedGate.{16,9,4} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,4}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_5 : feedGate.{16,9,5} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,5}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_6 : feedGate.{16,9,6} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,6}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_7 : feedGate.{16,9,7} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,7}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_8 : feedGate.{16,9,8} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem app9_9 : feedGate.{16,9,9} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,9}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl)

theorem lam0_10 : fnGate.{16,0,10} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,10}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam0_2 : fnGate.{16,0,2} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,2}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam0_3 : fnGate.{16,0,3} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,3}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam0_4 : fnGate.{16,0,4} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,4}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam0_5 : fnGate.{16,0,5} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,5}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam0_6 : fnGate.{16,0,6} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,6}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam0_7 : fnGate.{16,0,7} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,7}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam0_8 : fnGate.{16,0,8} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,8}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam0_9 : fnGate.{16,0,9} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,9}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam10_1 : fnGate.{16,10,1} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,1}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam10_10 : fnGate.{16,10,10} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,10}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam10_11 : fnGate.{16,10,11} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,11}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam10_9 : fnGate.{16,10,9} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam11_10 : fnGate.{16,11,10} ∈ palette.gates :=
  socket (r:=row.{11}) (l:=trio.{11,10}) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam1_1 : fnGate.{16,1,1} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,1}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam1_10 : fnGate.{16,1,10} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,10}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam1_9 : fnGate.{16,1,9} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,9}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam2_2 : fnGate.{16,2,2} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,2}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam2_9 : fnGate.{16,2,9} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,9}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam3_3 : fnGate.{16,3,3} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,3}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam3_9 : fnGate.{16,3,9} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,9}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam4_4 : fnGate.{16,4,4} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,4}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam4_9 : fnGate.{16,4,9} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,9}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam5_5 : fnGate.{16,5,5} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,5}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam5_9 : fnGate.{16,5,9} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,9}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam6_6 : fnGate.{16,6,6} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,6}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam6_9 : fnGate.{16,6,9} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,9}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam7_7 : fnGate.{16,7,7} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,7}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam7_9 : fnGate.{16,7,9} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,9}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam8_8 : fnGate.{16,8,8} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam8_9 : fnGate.{16,8,9} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,9}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam9_1 : fnGate.{16,9,1} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,1}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam9_10 : fnGate.{16,9,10} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,10}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem lam9_9 : fnGate.{16,9,9} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,9}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl)

theorem pi0_1 : prodGate.{16,0,1} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,1}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi0_10 : prodGate.{16,0,10} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,10}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi0_2 : prodGate.{16,0,2} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,2}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi0_3 : prodGate.{16,0,3} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,3}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi0_4 : prodGate.{16,0,4} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,4}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi0_5 : prodGate.{16,0,5} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,5}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi0_6 : prodGate.{16,0,6} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,6}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi0_7 : prodGate.{16,0,7} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,7}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi0_8 : prodGate.{16,0,8} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,8}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi0_9 : prodGate.{16,0,9} ∈ palette.gates :=
  socket (r:=row.{0}) (l:=trio.{0,9}) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi10_1 : prodGate.{16,10,1} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,1}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi10_10 : prodGate.{16,10,10} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,10}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi10_11 : prodGate.{16,10,11} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,11}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi10_9 : prodGate.{16,10,9} ∈ palette.gates :=
  socket (r:=row.{10}) (l:=trio.{10,9}) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_0 : prodGate.{16,1,0} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,0}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_1 : prodGate.{16,1,1} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,1}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_10 : prodGate.{16,1,10} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,10}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_2 : prodGate.{16,1,2} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,2}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_3 : prodGate.{16,1,3} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,3}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_4 : prodGate.{16,1,4} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,4}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_5 : prodGate.{16,1,5} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,5}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_6 : prodGate.{16,1,6} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,6}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_7 : prodGate.{16,1,7} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,7}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_8 : prodGate.{16,1,8} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,8}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi1_9 : prodGate.{16,1,9} ∈ palette.gates :=
  socket (r:=row.{1}) (l:=trio.{1,9}) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_1 : prodGate.{16,2,1} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,1}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_2 : prodGate.{16,2,2} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,2}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_3 : prodGate.{16,2,3} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,3}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_4 : prodGate.{16,2,4} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,4}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_5 : prodGate.{16,2,5} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,5}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_6 : prodGate.{16,2,6} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,6}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_7 : prodGate.{16,2,7} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,7}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_8 : prodGate.{16,2,8} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,8}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi2_9 : prodGate.{16,2,9} ∈ palette.gates :=
  socket (r:=row.{2}) (l:=trio.{2,9}) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi3_1 : prodGate.{16,3,1} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,1}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi3_2 : prodGate.{16,3,2} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,2}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi3_3 : prodGate.{16,3,3} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,3}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi3_4 : prodGate.{16,3,4} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,4}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi3_5 : prodGate.{16,3,5} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,5}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi3_6 : prodGate.{16,3,6} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,6}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi3_7 : prodGate.{16,3,7} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,7}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi3_8 : prodGate.{16,3,8} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,8}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi3_9 : prodGate.{16,3,9} ∈ palette.gates :=
  socket (r:=row.{3}) (l:=trio.{3,9}) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi4_1 : prodGate.{16,4,1} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,1}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi4_3 : prodGate.{16,4,3} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,3}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi4_4 : prodGate.{16,4,4} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,4}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi4_5 : prodGate.{16,4,5} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,5}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi4_6 : prodGate.{16,4,6} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,6}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi4_7 : prodGate.{16,4,7} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,7}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi4_8 : prodGate.{16,4,8} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,8}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi4_9 : prodGate.{16,4,9} ∈ palette.gates :=
  socket (r:=row.{4}) (l:=trio.{4,9}) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi5_1 : prodGate.{16,5,1} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,1}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi5_4 : prodGate.{16,5,4} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,4}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi5_5 : prodGate.{16,5,5} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,5}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi5_6 : prodGate.{16,5,6} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,6}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi5_7 : prodGate.{16,5,7} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,7}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi5_8 : prodGate.{16,5,8} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,8}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi5_9 : prodGate.{16,5,9} ∈ palette.gates :=
  socket (r:=row.{5}) (l:=trio.{5,9}) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi6_1 : prodGate.{16,6,1} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,1}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi6_5 : prodGate.{16,6,5} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,5}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi6_6 : prodGate.{16,6,6} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,6}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi6_7 : prodGate.{16,6,7} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,7}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi6_8 : prodGate.{16,6,8} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,8}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi6_9 : prodGate.{16,6,9} ∈ palette.gates :=
  socket (r:=row.{6}) (l:=trio.{6,9}) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi7_1 : prodGate.{16,7,1} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,1}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi7_6 : prodGate.{16,7,6} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,6}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi7_7 : prodGate.{16,7,7} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,7}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi7_8 : prodGate.{16,7,8} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,8}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi7_9 : prodGate.{16,7,9} ∈ palette.gates :=
  socket (r:=row.{7}) (l:=trio.{7,9}) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi8_1 : prodGate.{16,8,1} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,1}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi8_7 : prodGate.{16,8,7} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,7}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi8_8 : prodGate.{16,8,8} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,8}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi8_9 : prodGate.{16,8,9} ∈ palette.gates :=
  socket (r:=row.{8}) (l:=trio.{8,9}) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_0 : prodGate.{16,9,0} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,0}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_1 : prodGate.{16,9,1} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,1}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_10 : prodGate.{16,9,10} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,10}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_2 : prodGate.{16,9,2} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,2}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_3 : prodGate.{16,9,3} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,3}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_4 : prodGate.{16,9,4} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,4}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=4) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_5 : prodGate.{16,9,5} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,5}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_6 : prodGate.{16,9,6} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,6}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=6) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_7 : prodGate.{16,9,7} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,7}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_8 : prodGate.{16,9,8} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,8}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)

theorem pi9_9 : prodGate.{16,9,9} ∈ palette.gates :=
  socket (r:=row.{9}) (l:=trio.{9,9}) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl)

end Chart

end
end ReturnLaw.Clock
