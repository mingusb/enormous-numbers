import ClockTypes

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

set_option pp.maxSteps 500
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {r : Nat}

theorem readytwo00 {A : Type 0} (ha : Known.{16,2} palette A (r+96))
    {B : Type 0} (hb : Known.{16,2} palette B (r+96)) : Checked r (twoSorts.{0,0} A B) := by
  have v22 := Live.up (l0_1.use bare) (Nat.zero_le (r+0))
  have v23 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,2,_} v22)) (Nat.zero_le (r+0))
  have v24 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,2,_} v23)) (Nat.zero_le (r+0))
  have v25 := Live.up (l2_0.use (ReturnLaw.Clock.opened.{16,2,_} v22)) (Nat.zero_le (r+0))
  have v26 := Live.up (localInput.{16,2,_} v22) (Nat.zero_le (r+0))
  have v27 := appRule.{16,2,2,_} app2_2 v23 v24 v25 v26
  have v29 := ha.use bare
  have v168 := Live.up (localInput.{16,2,_} v23) (Nat.zero_le (r+0))
  have v446 := Live.up (l2_0.use bare) (Nat.zero_le (r+0))
  have v447 := appRule.{16,2,2,_} app2_2 v22 v23 v446 v29
  have v448 := ha.use (ReturnLaw.Clock.opened.{16,2,_} v22)
  have v449 := liftInput.{16,2,1,_} v26 v448
  have v450 := piRule.{16,1,1,_} pi1_1 v448 v449
  have v451 := adapt.{16,2,_} v447 (ReturnLaw.Clock.opened.{16,2,_} v22)
  have v452 := liftInput.{16,2,1,_} v27 v451
  have v453 := piRule.{16,1,1,_} pi1_1 v451 v452
  have v454 := liftInput.{16,2,1,_} v453 v450
  have v455 := piRule.{16,1,1,_} pi1_1 v450 v454
  have v456 := liftInput.{16,2,2,_} v26 v23
  have v457 := liftInput.{16,2,1,_} v168 v456
  have v458 := piRule.{16,1,1,_} pi1_1 v456 v457
  have v459 := liftInput.{16,2,2,_} v27 v23
  have v460 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,2,_} v24)) (Nat.zero_le (r+0))
  have v461 := Live.up (l2_0.use (ReturnLaw.Clock.opened.{16,2,_} v23)) (Nat.zero_le (r+0))
  have v462 := appRule.{16,2,2,_} app2_2 v24 v460 v461 v168
  have v463 := liftInput.{16,2,1,_} v462 v459
  have v464 := piRule.{16,1,1,_} pi1_1 v459 v463
  have v465 := liftInput.{16,2,1,_} v464 v458
  have v466 := piRule.{16,1,1,_} pi1_1 v458 v465
  have v467 := piRule.{16,2,1,_} pi2_1 v23 v466
  have v468 := Live.up (l0_0_14.use bare) (Nat.zero_le (r+0))
  have v469 := appRule.{16,2,2,_} app2_2 v22 v467 v468 v29
  have v470 := hb.use bare
  have v471 := appRule.{16,2,1,_} app2_1 v22 v455 v469 v470
  have v472 := liftInput.{16,2,1,_} v27 v448
  have v473 := piRule.{16,1,1,_} pi1_1 v448 v472
  have v474 := liftInput.{16,2,1,_} v453 v473
  have v475 := piRule.{16,1,1,_} pi1_1 v473 v474
  have v476 := liftInput.{16,2,1,_} v462 v456
  have v477 := piRule.{16,1,1,_} pi1_1 v456 v476
  have v478 := liftInput.{16,2,1,_} v464 v477
  have v479 := piRule.{16,1,1,_} pi1_1 v477 v478
  have v480 := piRule.{16,2,1,_} pi2_1 v23 v479
  have v481 := Live.up (l0_0_15.use bare) (Nat.zero_le (r+0))
  have v482 := appRule.{16,2,2,_} app2_2 v22 v480 v481 v29
  have v483 := appRule.{16,2,1,_} app2_1 v22 v475 v482 v470
  have v484 := ha.use (ReturnLaw.Clock.opened.{16,1,_} v26)
  have v485 := piRule.{16,1,1,_} pi1_1 v26 v484
  have v486 := liftInput.{16,2,1,_} v485 v448
  have v487 := piRule.{16,1,1,_} pi1_1 v448 v486
  have v488 := ha.use (ReturnLaw.Clock.opened.{16,1,_} v27)
  have v489 := piRule.{16,1,1,_} pi1_1 v27 v488
  have v490 := liftInput.{16,2,1,_} v489 v448
  have v491 := piRule.{16,1,1,_} pi1_1 v448 v490
  have v492 := liftInput.{16,2,1,_} v491 v487
  have v493 := piRule.{16,1,1,_} pi1_1 v487 v492
  have v494 := liftInput.{16,2,1,_} v456 v168
  have v495 := piRule.{16,1,1,_} pi1_1 v168 v494
  have v496 := liftInput.{16,2,1,_} v495 v456
  have v497 := piRule.{16,1,1,_} pi1_1 v456 v496
  have v498 := liftInput.{16,2,1,_} v456 v462
  have v499 := piRule.{16,1,1,_} pi1_1 v462 v498
  have v500 := liftInput.{16,2,1,_} v499 v456
  have v501 := piRule.{16,1,1,_} pi1_1 v456 v500
  have v502 := liftInput.{16,2,1,_} v501 v497
  have v503 := piRule.{16,1,1,_} pi1_1 v497 v502
  have v504 := piRule.{16,2,1,_} pi2_1 v23 v503
  have v505 := Live.up (l0_0_16.use bare) (Nat.zero_le (r+0))
  have v506 := appRule.{16,2,2,_} app2_2 v22 v504 v505 v29
  have v507 := appRule.{16,2,1,_} app2_1 v22 v493 v506 v470
  exact takeOne (safeCall00 ha hb) <|
    takeOne (safeClose00 ha hb) <|
    takeOne (send0 (Live.up v471 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    takeOne (send0 (Live.up v483 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    takeOne (send0 (Live.up v507 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    noCards

theorem readytwo09 {A : Type 0} (ha : Known.{16,2} palette A (r+96))
    {B : Type 9} (hb : Known.{16,11} palette B (r+96)) : Checked r (twoSorts.{0,9} A B) := by
  have v10 := Live.up (l0_10.use bare) (Nat.zero_le (r+0))
  have v11 := Live.up (localInput.{16,11,_} v10) (Nat.zero_le (r+0))
  have v22 := Live.up (l0_1.use bare) (Nat.zero_le (r+0))
  have v23 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,2,_} v22)) (Nat.zero_le (r+0))
  have v24 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,2,_} v23)) (Nat.zero_le (r+0))
  have v25 := Live.up (l2_0.use (ReturnLaw.Clock.opened.{16,2,_} v22)) (Nat.zero_le (r+0))
  have v26 := Live.up (localInput.{16,2,_} v22) (Nat.zero_le (r+0))
  have v27 := appRule.{16,2,2,_} app2_2 v23 v24 v25 v26
  have v29 := ha.use bare
  have v446 := Live.up (l2_0.use bare) (Nat.zero_le (r+0))
  have v447 := appRule.{16,2,2,_} app2_2 v22 v23 v446 v29
  have v510 := ha.use (ReturnLaw.Clock.opened.{16,11,_} v10)
  have v511 := liftInput.{16,11,1,_} v11 v510
  have v512 := piRule.{16,1,10,_} pi1_10 v510 v511
  have v513 := adapt.{16,2,_} v447 (ReturnLaw.Clock.opened.{16,11,_} v10)
  have v514 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,11,_} v10)) (Nat.zero_le (r+0))
  have v515 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,11,_} v514)) (Nat.zero_le (r+0))
  have v516 := Live.up (l11_0.use (ReturnLaw.Clock.opened.{16,11,_} v10)) (Nat.zero_le (r+0))
  have v517 := appRule.{16,11,11,_} app11_11 v514 v515 v516 v11
  have v518 := liftInput.{16,11,1,_} v517 v513
  have v519 := piRule.{16,1,10,_} pi1_10 v513 v518
  have v520 := liftInput.{16,11,10,_} v519 v512
  have v521 := piRule.{16,10,10,_} pi10_10 v512 v520
  have v522 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,2,_} v22)) (Nat.zero_le (r+0))
  have v523 := liftInput.{16,2,11,_} v26 v522
  have v524 := Live.up (localInput.{16,11,_} v522) (Nat.zero_le (r+0))
  have v525 := liftInput.{16,11,1,_} v524 v523
  have v526 := piRule.{16,1,10,_} pi1_10 v523 v525
  have v527 := liftInput.{16,2,11,_} v27 v522
  have v528 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,11,_} v522)) (Nat.zero_le (r+0))
  have v529 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,11,_} v528)) (Nat.zero_le (r+0))
  have v530 := Live.up (l11_0.use (ReturnLaw.Clock.opened.{16,11,_} v522)) (Nat.zero_le (r+0))
  have v531 := appRule.{16,11,11,_} app11_11 v528 v529 v530 v524
  have v532 := liftInput.{16,11,1,_} v531 v527
  have v533 := piRule.{16,1,10,_} pi1_10 v527 v532
  have v534 := liftInput.{16,11,10,_} v533 v526
  have v535 := piRule.{16,10,10,_} pi10_10 v526 v534
  have v536 := piRule.{16,11,10,_} pi11_10 v522 v535
  have v537 := Live.up (l0_9_14.use bare) (Nat.zero_le (r+0))
  have v538 := appRule.{16,2,11,_} app2_11 v22 v536 v537 v29
  have v539 := hb.use bare
  have v540 := appRule.{16,11,10,_} app11_10 v10 v521 v538 v539
  have v541 := liftInput.{16,11,1,_} v517 v510
  have v542 := piRule.{16,1,10,_} pi1_10 v510 v541
  have v543 := liftInput.{16,11,10,_} v519 v542
  have v544 := piRule.{16,10,10,_} pi10_10 v542 v543
  have v545 := liftInput.{16,11,1,_} v531 v523
  have v546 := piRule.{16,1,10,_} pi1_10 v523 v545
  have v547 := liftInput.{16,11,10,_} v533 v546
  have v548 := piRule.{16,10,10,_} pi10_10 v546 v547
  have v549 := piRule.{16,11,10,_} pi11_10 v522 v548
  have v550 := Live.up (l0_9_15.use bare) (Nat.zero_le (r+0))
  have v551 := appRule.{16,2,11,_} app2_11 v22 v549 v550 v29
  have v552 := appRule.{16,11,10,_} app11_10 v10 v544 v551 v539
  have v553 := ha.use (ReturnLaw.Clock.opened.{16,10,_} v11)
  have v554 := piRule.{16,10,1,_} pi10_1 v11 v553
  have v555 := liftInput.{16,11,1,_} v554 v510
  have v556 := piRule.{16,1,10,_} pi1_10 v510 v555
  have v557 := ha.use (ReturnLaw.Clock.opened.{16,10,_} v517)
  have v558 := piRule.{16,10,1,_} pi10_1 v517 v557
  have v559 := liftInput.{16,11,1,_} v558 v510
  have v560 := piRule.{16,1,10,_} pi1_10 v510 v559
  have v561 := liftInput.{16,11,10,_} v560 v556
  have v562 := piRule.{16,10,10,_} pi10_10 v556 v561
  have v563 := liftInput.{16,2,10,_} v523 v524
  have v564 := piRule.{16,10,1,_} pi10_1 v524 v563
  have v565 := liftInput.{16,11,1,_} v564 v523
  have v566 := piRule.{16,1,10,_} pi1_10 v523 v565
  have v567 := liftInput.{16,2,10,_} v523 v531
  have v568 := piRule.{16,10,1,_} pi10_1 v531 v567
  have v569 := liftInput.{16,11,1,_} v568 v523
  have v570 := piRule.{16,1,10,_} pi1_10 v523 v569
  have v571 := liftInput.{16,11,10,_} v570 v566
  have v572 := piRule.{16,10,10,_} pi10_10 v566 v571
  have v573 := piRule.{16,11,10,_} pi11_10 v522 v572
  have v574 := Live.up (l0_9_16.use bare) (Nat.zero_le (r+0))
  have v575 := appRule.{16,2,11,_} app2_11 v22 v573 v574 v29
  have v576 := appRule.{16,11,10,_} app11_10 v10 v562 v575 v539
  exact takeOne (safeCall09 ha hb) <|
    takeOne (safeClose09 ha hb) <|
    takeOne (send9 (Live.up v540 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    takeOne (send9 (Live.up v552 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    takeOne (send9 (Live.up v576 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    noCards

theorem readytwo90 {A : Type 9} (ha : Known.{16,11} palette A (r+96))
    {B : Type 0} (hb : Known.{16,2} palette B (r+96)) : Checked r (twoSorts.{9,0} A B) := by
  have v10 := Live.up (l0_10.use bare) (Nat.zero_le (r+0))
  have v11 := Live.up (localInput.{16,11,_} v10) (Nat.zero_le (r+0))
  have v22 := Live.up (l0_1.use bare) (Nat.zero_le (r+0))
  have v23 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,2,_} v22)) (Nat.zero_le (r+0))
  have v24 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,2,_} v23)) (Nat.zero_le (r+0))
  have v25 := Live.up (l2_0.use (ReturnLaw.Clock.opened.{16,2,_} v22)) (Nat.zero_le (r+0))
  have v26 := Live.up (localInput.{16,2,_} v22) (Nat.zero_le (r+0))
  have v27 := appRule.{16,2,2,_} app2_2 v23 v24 v25 v26
  have v470 := hb.use bare
  have v514 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,11,_} v10)) (Nat.zero_le (r+0))
  have v515 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,11,_} v514)) (Nat.zero_le (r+0))
  have v516 := Live.up (l11_0.use (ReturnLaw.Clock.opened.{16,11,_} v10)) (Nat.zero_le (r+0))
  have v517 := appRule.{16,11,11,_} app11_11 v514 v515 v516 v11
  have v580 := ha.use bare
  have v981 := Live.up (l11_0.use bare) (Nat.zero_le (r+0))
  have v982 := appRule.{16,11,11,_} app11_11 v10 v514 v981 v580
  have v983 := ha.use (ReturnLaw.Clock.opened.{16,2,_} v22)
  have v984 := liftInput.{16,2,10,_} v26 v983
  have v985 := piRule.{16,10,1,_} pi10_1 v983 v984
  have v986 := adapt.{16,11,_} v982 (ReturnLaw.Clock.opened.{16,2,_} v22)
  have v987 := liftInput.{16,2,10,_} v27 v986
  have v988 := piRule.{16,10,1,_} pi10_1 v986 v987
  have v989 := liftInput.{16,11,10,_} v988 v985
  have v990 := piRule.{16,10,10,_} pi10_10 v985 v989
  have v991 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,11,_} v10)) (Nat.zero_le (r+0))
  have v992 := liftInput.{16,11,2,_} v11 v991
  have v993 := Live.up (localInput.{16,2,_} v991) (Nat.zero_le (r+0))
  have v994 := liftInput.{16,2,10,_} v993 v992
  have v995 := piRule.{16,10,1,_} pi10_1 v992 v994
  have v996 := liftInput.{16,11,2,_} v517 v991
  have v997 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,2,_} v991)) (Nat.zero_le (r+0))
  have v998 := Live.up (l0_1.use (ReturnLaw.Clock.opened.{16,2,_} v997)) (Nat.zero_le (r+0))
  have v999 := Live.up (l2_0.use (ReturnLaw.Clock.opened.{16,2,_} v991)) (Nat.zero_le (r+0))
  have v1000 := appRule.{16,2,2,_} app2_2 v997 v998 v999 v993
  have v1001 := liftInput.{16,2,10,_} v1000 v996
  have v1002 := piRule.{16,10,1,_} pi10_1 v996 v1001
  have v1003 := liftInput.{16,11,10,_} v1002 v995
  have v1004 := piRule.{16,10,10,_} pi10_10 v995 v1003
  have v1005 := piRule.{16,2,10,_} pi2_10 v991 v1004
  have v1006 := Live.up (l9_0_14.use bare) (Nat.zero_le (r+0))
  have v1007 := appRule.{16,11,10,_} app11_10 v10 v1005 v1006 v580
  have v1008 := appRule.{16,2,10,_} app2_10 v22 v990 v1007 v470
  have v1009 := liftInput.{16,2,10,_} v27 v983
  have v1010 := piRule.{16,10,1,_} pi10_1 v983 v1009
  have v1011 := liftInput.{16,11,10,_} v988 v1010
  have v1012 := piRule.{16,10,10,_} pi10_10 v1010 v1011
  have v1013 := liftInput.{16,2,10,_} v1000 v992
  have v1014 := piRule.{16,10,1,_} pi10_1 v992 v1013
  have v1015 := liftInput.{16,11,10,_} v1002 v1014
  have v1016 := piRule.{16,10,10,_} pi10_10 v1014 v1015
  have v1017 := piRule.{16,2,10,_} pi2_10 v991 v1016
  have v1018 := Live.up (l9_0_15.use bare) (Nat.zero_le (r+0))
  have v1019 := appRule.{16,11,10,_} app11_10 v10 v1017 v1018 v580
  have v1020 := appRule.{16,2,10,_} app2_10 v22 v1012 v1019 v470
  have v1021 := ha.use (ReturnLaw.Clock.opened.{16,1,_} v26)
  have v1022 := piRule.{16,1,10,_} pi1_10 v26 v1021
  have v1023 := liftInput.{16,11,10,_} v1022 v983
  have v1024 := piRule.{16,10,10,_} pi10_10 v983 v1023
  have v1025 := ha.use (ReturnLaw.Clock.opened.{16,1,_} v27)
  have v1026 := piRule.{16,1,10,_} pi1_10 v27 v1025
  have v1027 := liftInput.{16,11,10,_} v1026 v983
  have v1028 := piRule.{16,10,10,_} pi10_10 v983 v1027
  have v1029 := liftInput.{16,11,10,_} v1028 v1024
  have v1030 := piRule.{16,10,10,_} pi10_10 v1024 v1029
  have v1031 := liftInput.{16,11,1,_} v992 v993
  have v1032 := piRule.{16,1,10,_} pi1_10 v993 v1031
  have v1033 := liftInput.{16,11,10,_} v1032 v992
  have v1034 := piRule.{16,10,10,_} pi10_10 v992 v1033
  have v1035 := liftInput.{16,11,1,_} v992 v1000
  have v1036 := piRule.{16,1,10,_} pi1_10 v1000 v1035
  have v1037 := liftInput.{16,11,10,_} v1036 v992
  have v1038 := piRule.{16,10,10,_} pi10_10 v992 v1037
  have v1039 := liftInput.{16,11,10,_} v1038 v1034
  have v1040 := piRule.{16,10,10,_} pi10_10 v1034 v1039
  have v1041 := piRule.{16,2,10,_} pi2_10 v991 v1040
  have v1042 := Live.up (l9_0_16.use bare) (Nat.zero_le (r+0))
  have v1043 := appRule.{16,11,10,_} app11_10 v10 v1041 v1042 v580
  have v1044 := appRule.{16,2,10,_} app2_10 v22 v1030 v1043 v470
  exact takeOne (safeCall90 ha hb) <|
    takeOne (safeClose90 ha hb) <|
    takeOne (send9 (Live.up v1008 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    takeOne (send9 (Live.up v1020 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    takeOne (send9 (Live.up v1044 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    noCards

theorem readytwo99 {A : Type 9} (ha : Known.{16,11} palette A (r+96))
    {B : Type 9} (hb : Known.{16,11} palette B (r+96)) : Checked r (twoSorts.{9,9} A B) := by
  have v10 := Live.up (l0_10.use bare) (Nat.zero_le (r+0))
  have v11 := Live.up (localInput.{16,11,_} v10) (Nat.zero_le (r+0))
  have v514 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,11,_} v10)) (Nat.zero_le (r+0))
  have v515 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,11,_} v514)) (Nat.zero_le (r+0))
  have v516 := Live.up (l11_0.use (ReturnLaw.Clock.opened.{16,11,_} v10)) (Nat.zero_le (r+0))
  have v517 := appRule.{16,11,11,_} app11_11 v514 v515 v516 v11
  have v539 := hb.use bare
  have v580 := ha.use bare
  have v719 := Live.up (localInput.{16,11,_} v514) (Nat.zero_le (r+0))
  have v981 := Live.up (l11_0.use bare) (Nat.zero_le (r+0))
  have v982 := appRule.{16,11,11,_} app11_11 v10 v514 v981 v580
  have v1047 := ha.use (ReturnLaw.Clock.opened.{16,11,_} v10)
  have v1048 := liftInput.{16,11,10,_} v11 v1047
  have v1049 := piRule.{16,10,10,_} pi10_10 v1047 v1048
  have v1050 := adapt.{16,11,_} v982 (ReturnLaw.Clock.opened.{16,11,_} v10)
  have v1051 := liftInput.{16,11,10,_} v517 v1050
  have v1052 := piRule.{16,10,10,_} pi10_10 v1050 v1051
  have v1053 := liftInput.{16,11,10,_} v1052 v1049
  have v1054 := piRule.{16,10,10,_} pi10_10 v1049 v1053
  have v1055 := liftInput.{16,11,11,_} v11 v514
  have v1056 := liftInput.{16,11,10,_} v719 v1055
  have v1057 := piRule.{16,10,10,_} pi10_10 v1055 v1056
  have v1058 := liftInput.{16,11,11,_} v517 v514
  have v1059 := Live.up (l0_10.use (ReturnLaw.Clock.opened.{16,11,_} v515)) (Nat.zero_le (r+0))
  have v1060 := Live.up (l11_0.use (ReturnLaw.Clock.opened.{16,11,_} v514)) (Nat.zero_le (r+0))
  have v1061 := appRule.{16,11,11,_} app11_11 v515 v1059 v1060 v719
  have v1062 := liftInput.{16,11,10,_} v1061 v1058
  have v1063 := piRule.{16,10,10,_} pi10_10 v1058 v1062
  have v1064 := liftInput.{16,11,10,_} v1063 v1057
  have v1065 := piRule.{16,10,10,_} pi10_10 v1057 v1064
  have v1066 := piRule.{16,11,10,_} pi11_10 v514 v1065
  have v1067 := Live.up (l9_9_14.use bare) (Nat.zero_le (r+0))
  have v1068 := appRule.{16,11,11,_} app11_11 v10 v1066 v1067 v580
  have v1069 := appRule.{16,11,10,_} app11_10 v10 v1054 v1068 v539
  have v1070 := liftInput.{16,11,10,_} v517 v1047
  have v1071 := piRule.{16,10,10,_} pi10_10 v1047 v1070
  have v1072 := liftInput.{16,11,10,_} v1052 v1071
  have v1073 := piRule.{16,10,10,_} pi10_10 v1071 v1072
  have v1074 := liftInput.{16,11,10,_} v1061 v1055
  have v1075 := piRule.{16,10,10,_} pi10_10 v1055 v1074
  have v1076 := liftInput.{16,11,10,_} v1063 v1075
  have v1077 := piRule.{16,10,10,_} pi10_10 v1075 v1076
  have v1078 := piRule.{16,11,10,_} pi11_10 v514 v1077
  have v1079 := Live.up (l9_9_15.use bare) (Nat.zero_le (r+0))
  have v1080 := appRule.{16,11,11,_} app11_11 v10 v1078 v1079 v580
  have v1081 := appRule.{16,11,10,_} app11_10 v10 v1073 v1080 v539
  have v1082 := ha.use (ReturnLaw.Clock.opened.{16,10,_} v11)
  have v1083 := piRule.{16,10,10,_} pi10_10 v11 v1082
  have v1084 := liftInput.{16,11,10,_} v1083 v1047
  have v1085 := piRule.{16,10,10,_} pi10_10 v1047 v1084
  have v1086 := ha.use (ReturnLaw.Clock.opened.{16,10,_} v517)
  have v1087 := piRule.{16,10,10,_} pi10_10 v517 v1086
  have v1088 := liftInput.{16,11,10,_} v1087 v1047
  have v1089 := piRule.{16,10,10,_} pi10_10 v1047 v1088
  have v1090 := liftInput.{16,11,10,_} v1089 v1085
  have v1091 := piRule.{16,10,10,_} pi10_10 v1085 v1090
  have v1092 := liftInput.{16,11,10,_} v1055 v719
  have v1093 := piRule.{16,10,10,_} pi10_10 v719 v1092
  have v1094 := liftInput.{16,11,10,_} v1093 v1055
  have v1095 := piRule.{16,10,10,_} pi10_10 v1055 v1094
  have v1096 := liftInput.{16,11,10,_} v1055 v1061
  have v1097 := piRule.{16,10,10,_} pi10_10 v1061 v1096
  have v1098 := liftInput.{16,11,10,_} v1097 v1055
  have v1099 := piRule.{16,10,10,_} pi10_10 v1055 v1098
  have v1100 := liftInput.{16,11,10,_} v1099 v1095
  have v1101 := piRule.{16,10,10,_} pi10_10 v1095 v1100
  have v1102 := piRule.{16,11,10,_} pi11_10 v514 v1101
  have v1103 := Live.up (l9_9_16.use bare) (Nat.zero_le (r+0))
  have v1104 := appRule.{16,11,11,_} app11_11 v10 v1102 v1103 v580
  have v1105 := appRule.{16,11,10,_} app11_10 v10 v1091 v1104 v539
  exact takeOne (safeCall99 ha hb) <|
    takeOne (safeClose99 ha hb) <|
    takeOne (send9 (Live.up v1069 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    takeOne (send9 (Live.up v1081 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    takeOne (send9 (Live.up v1105 (n:=r+128) (by
      simp only [Nat.add_assoc, Nat.add_max_add_left, Nat.add_le_add_iff_left]
      decide))) <|
    noCards

end
end ReturnLaw.Transfer
