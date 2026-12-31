import Survey.Trace3Join001
namespace DemandFour.Poly.T3
open Audit
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem calls468 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 0 4937 :=
  Audit.branch 1 245778 (by decide +kernel) calls469

theorem calls481 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 0) 229393 2485 :=
  Audit.split (a := 1937) (b := 548) 4 (by decide +kernel) calls482 calls483

theorem calls479 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 229394 3104 :=
  Audit.split (a := 619) (b := 2485) 0 (by decide +kernel) calls480 calls481

theorem calls478 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 0 3104 :=
  Audit.branch 1 229394 (by decide +kernel) calls479

theorem calls492 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 0) 4) 8) 7681 2356 :=
  Audit.split (a := 1252) (b := 1104) 9 (by decide +kernel) calls493 calls494

theorem calls490 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 0) 4) 7937 3253 :=
  Audit.split (a := 897) (b := 2356) 8 (by decide +kernel) calls491 calls492

theorem calls489 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 0) 4) 0 3253 :=
  Audit.branch 0 7937 (by decide +kernel) calls490

theorem calls488 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 0) 196625 3740 :=
  Audit.split (a := 3253) (b := 487) 4 (by decide +kernel) calls489 calls495

theorem calls486 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 196626 4741 :=
  Audit.split (a := 1001) (b := 3740) 0 (by decide +kernel) calls487 calls488

theorem calls485 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 0 4741 :=
  Audit.branch 1 196626 (by decide +kernel) calls486

theorem calls498 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 17) 65554 3071 :=
  Audit.split (a := 1354) (b := 1717) 0 (by decide +kernel) calls499 calls500

theorem calls497 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 17) 0 3071 :=
  Audit.branch 1 65554 (by decide +kernel) calls498

theorem calls501 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 17) 671088641 2816 :=
  Audit.split (a := 1925) (b := 891) 27 (by decide +kernel) calls502 calls503

theorem calls496 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 15) 671219713 5887 :=
  Audit.split (a := 3071) (b := 2816) 17 (by decide +kernel) calls497 calls501

theorem calls484 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 14) 671252481 10628 :=
  Audit.split (a := 4741) (b := 5887) 15 (by decide +kernel) calls485 calls496

theorem calls477 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 671268865 13732 :=
  Audit.split (a := 3104) (b := 10628) 14 (by decide +kernel) calls478 calls484

theorem calls467 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 671277057 18669 :=
  Audit.split (a := 4937) (b := 13732) 13 (by decide +kernel) calls468 calls477

theorem calls457 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 671277185 23059 :=
  Audit.split (a := 4390) (b := 18669) 7 (by decide +kernel) calls458 calls467

theorem calls423 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 671277193 39334 :=
  Audit.split (a := 16275) (b := 23059) 3 (by decide +kernel) calls424 calls457

theorem calls422 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 0 39334 :=
  Audit.branch 14 671277193 (by decide +kernel) calls423

theorem calls514 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 7) 10) 1409368065 2440 :=
  Audit.split (a := 502) (b := 1938) 14 (by decide +kernel) calls515 calls516

theorem calls512 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 7) 1409369089 2650 :=
  Audit.split (a := 210) (b := 2440) 10 (by decide +kernel) calls513 calls514

theorem calls510 : checked dataAudit (yes dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 1409369217 3059 :=
  Audit.split (a := 409) (b := 2650) 7 (by decide +kernel) calls511 calls512

theorem calls509 : checked dataAudit (yes dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 0 3059 :=
  Audit.branch 6 1409369217 (by decide +kernel) calls510

theorem calls519 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 3) 245905 2678 :=
  Audit.split (a := 413) (b := 2265) 4 (by decide +kernel) calls520 calls521

theorem calls518 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 3) 0 2678 :=
  Audit.branch 1 245905 (by decide +kernel) calls519

theorem calls524 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 3) 4) 245889 2709 :=
  Audit.split (a := 1432) (b := 1277) 7 (by decide +kernel) calls525 calls526

theorem calls523 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 3) 4) 0 2709 :=
  Audit.branch 1 245889 (by decide +kernel) calls524

theorem calls522 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 3) 7825 3571 :=
  Audit.split (a := 2709) (b := 862) 4 (by decide +kernel) calls523 calls527

theorem calls517 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0) 7833 6249 :=
  Audit.split (a := 2678) (b := 3571) 3 (by decide +kernel) calls518 calls522

theorem calls508 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 7834 9308 :=
  Audit.split (a := 3059) (b := 6249) 0 (by decide +kernel) calls509 calls517

theorem calls507 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 0 9308 :=
  Audit.branch 0 7834 (by decide +kernel) calls508

theorem calls538 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 0) 7) 10) 16) 1409286145 2288 :=
  Audit.split (a := 450) (b := 1838) 26 (by decide +kernel) calls539 calls540

theorem calls536 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 0) 7) 10) 1409351681 2697 :=
  Audit.split (a := 409) (b := 2288) 16 (by decide +kernel) calls537 calls538

theorem calls534 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 0) 7) 1409352705 3050 :=
  Audit.split (a := 353) (b := 2697) 10 (by decide +kernel) calls535 calls536

theorem calls532 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 0) 1409352833 3511 :=
  Audit.split (a := 461) (b := 3050) 7 (by decide +kernel) calls533 calls534

theorem calls531 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 0) 0 3511 :=
  Audit.branch 6 1409352833 (by decide +kernel) calls532

theorem calls541 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 0) 229529 3604 :=
  Audit.split (a := 2193) (b := 1411) 3 (by decide +kernel) calls542 calls543

theorem calls530 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 229530 7115 :=
  Audit.split (a := 3511) (b := 3604) 0 (by decide +kernel) calls531 calls541

theorem calls529 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 0 7115 :=
  Audit.branch 1 229530 (by decide +kernel) calls530

theorem calls550 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 16) 0) 7) 1409287169 2559 :=
  Audit.split (a := 434) (b := 2125) 10 (by decide +kernel) calls551 calls552

theorem calls548 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 16) 0) 1409287297 2990 :=
  Audit.split (a := 431) (b := 2559) 7 (by decide +kernel) calls549 calls550

theorem calls547 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 16) 0) 0 2990 :=
  Audit.branch 6 1409287297 (by decide +kernel) calls548

theorem calls553 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 16) 0) 163993 2568 :=
  Audit.split (a := 1489) (b := 1079) 3 (by decide +kernel) calls554 calls555

theorem calls546 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 16) 163994 5558 :=
  Audit.split (a := 2990) (b := 2568) 0 (by decide +kernel) calls547 calls553

theorem calls545 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 16) 0 5558 :=
  Audit.branch 1 163994 (by decide +kernel) calls546

theorem calls556 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 16) 1343488001 2294 :=
  Audit.split (a := 674) (b := 1620) 18 (by decide +kernel) calls557 calls558

theorem calls544 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 14) 1343553537 7852 :=
  Audit.split (a := 5558) (b := 2294) 16 (by decide +kernel) calls545 calls556

theorem calls528 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 8) 1343569921 14967 :=
  Audit.split (a := 7115) (b := 7852) 14 (by decide +kernel) calls529 calls544

theorem calls506 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 1343570177 24275 :=
  Audit.split (a := 9308) (b := 14967) 8 (by decide +kernel) calls507 calls528

theorem calls505 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 0 24275 :=
  Audit.branch 15 1343570177 (by decide +kernel) calls506

theorem calls569 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 7) 15) 1040187393 2874 :=
  Audit.split (a := 1254) (b := 1620) 25 (by decide +kernel) calls570 calls571

theorem calls567 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 7) 1040220161 3238 :=
  Audit.split (a := 364) (b := 2874) 15 (by decide +kernel) calls568 calls569

theorem calls565 : checked dataAudit (yes dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 1040220289 3326 :=
  Audit.split (a := 88) (b := 3238) 7 (by decide +kernel) calls566 calls567

theorem calls564 : checked dataAudit (yes dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 0 3326 :=
  Audit.branch 5 1040220289 (by decide +kernel) calls565

theorem calls578 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 7) 15) 7937 2529 :=
  Audit.split (a := 558) (b := 1971) 8 (by decide +kernel) calls579 calls580

theorem calls577 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 7) 15) 0 2529 :=
  Audit.branch 0 7937 (by decide +kernel) calls578

theorem calls581 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 7) 15) 196609 2749 :=
  Audit.split (a := 1014) (b := 1735) 16 (by decide +kernel) calls582 calls583

theorem calls576 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 7) 229377 5278 :=
  Audit.split (a := 2529) (b := 2749) 15 (by decide +kernel) calls577 calls581

theorem calls574 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 229505 6475 :=
  Audit.split (a := 1197) (b := 5278) 7 (by decide +kernel) calls575 calls576

theorem calls572 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 229521 8684 :=
  Audit.split (a := 2209) (b := 6475) 4 (by decide +kernel) calls573 calls574

theorem calls563 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 229529 12010 :=
  Audit.split (a := 3326) (b := 8684) 3 (by decide +kernel) calls564 calls572

theorem calls562 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 0 12010 :=
  Audit.branch 1 229529 (by decide +kernel) calls563

theorem calls590 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 7) 229377 2806 :=
  Audit.split (a := 844) (b := 1962) 15 (by decide +kernel) calls591 calls592

theorem calls588 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 229505 3155 :=
  Audit.split (a := 349) (b := 2806) 7 (by decide +kernel) calls589 calls590

theorem calls587 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 0 3155 :=
  Audit.branch 1 229505 (by decide +kernel) calls588

theorem calls593 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 229505 3607 :=
  Audit.split (a := 2275) (b := 1332) 7 (by decide +kernel) calls594 calls595

theorem calls586 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 229521 6762 :=
  Audit.split (a := 3155) (b := 3607) 4 (by decide +kernel) calls587 calls593

theorem calls585 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 0 6762 :=
  Audit.branch 1 229521 (by decide +kernel) calls586

theorem calls600 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 7) 7937 4124 :=
  Audit.split (a := 2004) (b := 2120) 8 (by decide +kernel) calls601 calls602

theorem calls599 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 7) 0 4124 :=
  Audit.branch 0 7937 (by decide +kernel) calls600

theorem calls598 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 229505 5584 :=
  Audit.split (a := 4124) (b := 1460) 7 (by decide +kernel) calls599 calls603

theorem calls597 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 4) 0 5584 :=
  Audit.branch 1 229505 (by decide +kernel) calls598

theorem calls596 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 3) 229521 6402 :=
  Audit.split (a := 5584) (b := 818) 4 (by decide +kernel) calls597 calls604

theorem calls584 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0) 229529 13164 :=
  Audit.split (a := 6762) (b := 6402) 3 (by decide +kernel) calls585 calls596

theorem calls561 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 229530 25174 :=
  Audit.split (a := 12010) (b := 13164) 0 (by decide +kernel) calls562 calls584

theorem calls560 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 0 25174 :=
  Audit.branch 1 229530 (by decide +kernel) calls561

theorem calls617 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 3) 4) 7) 16) 7937 2435 :=
  Audit.split (a := 958) (b := 1477) 8 (by decide +kernel) calls618 calls619

theorem calls616 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 3) 4) 7) 16) 0 2435 :=
  Audit.branch 0 7937 (by decide +kernel) calls617

theorem calls615 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 3) 4) 7) 196609 2931 :=
  Audit.split (a := 2435) (b := 496) 16 (by decide +kernel) calls616 calls620

theorem calls613 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 3) 4) 196737 3302 :=
  Audit.split (a := 371) (b := 2931) 7 (by decide +kernel) calls614 calls615

theorem calls611 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 3) 196753 4287 :=
  Audit.split (a := 985) (b := 3302) 4 (by decide +kernel) calls612 calls613

theorem calls609 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 196761 5300 :=
  Audit.split (a := 1013) (b := 4287) 3 (by decide +kernel) calls610 calls611

theorem calls608 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 0 5300 :=
  Audit.branch 1 196761 (by decide +kernel) calls609

theorem calls623 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 3) 196753 2588 :=
  Audit.split (a := 1089) (b := 1499) 4 (by decide +kernel) calls624 calls625

theorem calls622 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 3) 0 2588 :=
  Audit.branch 1 196753 (by decide +kernel) calls623

theorem calls626 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 3) 196753 2416 :=
  Audit.split (a := 2047) (b := 369) 4 (by decide +kernel) calls627 calls628

theorem calls621 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0) 196761 5004 :=
  Audit.split (a := 2588) (b := 2416) 3 (by decide +kernel) calls622 calls626

theorem calls607 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 196762 10304 :=
  Audit.split (a := 5300) (b := 5004) 0 (by decide +kernel) calls608 calls621

theorem calls606 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 0 10304 :=
  Audit.branch 1 196762 (by decide +kernel) calls607

theorem calls637 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 0) 3) 4) 131201 2628 :=
  Audit.split (a := 1224) (b := 1404) 7 (by decide +kernel) calls638 calls639

theorem calls635 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 0) 3) 131217 3844 :=
  Audit.split (a := 1216) (b := 2628) 4 (by decide +kernel) calls636 calls637

theorem calls633 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 0) 131225 5262 :=
  Audit.split (a := 1418) (b := 3844) 3 (by decide +kernel) calls634 calls635

theorem calls632 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 0) 0 5262 :=
  Audit.branch 1 131225 (by decide +kernel) calls633

theorem calls640 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 0) 131225 3125 :=
  Audit.split (a := 1407) (b := 1718) 3 (by decide +kernel) calls641 calls642

theorem calls631 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 131226 8387 :=
  Audit.split (a := 5262) (b := 3125) 0 (by decide +kernel) calls632 calls640

theorem calls630 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 0 8387 :=
  Audit.branch 1 131226 (by decide +kernel) calls631

theorem calls647 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 26) 0) 131225 2285 :=
  Audit.split (a := 721) (b := 1564) 3 (by decide +kernel) calls648 calls649

theorem calls646 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 26) 0) 0 2285 :=
  Audit.branch 1 131225 (by decide +kernel) calls647

theorem calls645 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 26) 131226 3685 :=
  Audit.split (a := 2285) (b := 1400) 0 (by decide +kernel) calls646 calls650

theorem calls644 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 26) 0 3685 :=
  Audit.branch 1 131226 (by decide +kernel) calls645

theorem calls643 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 16) 335544321 4969 :=
  Audit.split (a := 3685) (b := 1284) 26 (by decide +kernel) calls644 calls651

theorem calls629 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 15) 335609857 13356 :=
  Audit.split (a := 8387) (b := 4969) 16 (by decide +kernel) calls630 calls643

theorem calls605 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 14) 335642625 23660 :=
  Audit.split (a := 10304) (b := 13356) 15 (by decide +kernel) calls606 calls629

theorem calls559 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 13) 335659009 48834 :=
  Audit.split (a := 25174) (b := 23660) 14 (by decide +kernel) calls560 calls605

theorem calls504 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 335667201 73109 :=
  Audit.split (a := 24275) (b := 48834) 13 (by decide +kernel) calls505 calls559

theorem calls421 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 335667265 112443 :=
  Audit.split (a := 39334) (b := 73109) 6 (by decide +kernel) calls422 calls504

theorem calls336 : checked dataAudit (no dataAudit (no dataAudit root 1) 2) 335667297 157737 :=
  Audit.split (a := 45294) (b := 112443) 5 (by decide +kernel) calls337 calls421

theorem calls187 : checked dataAudit (no dataAudit root 1) 335667301 237629 :=
  Audit.split (a := 79892) (b := 157737) 2 (by decide +kernel) calls188 calls336

theorem calls1 : checked dataAudit root 335667303 328944 :=
  Audit.split (a := 91315) (b := 237629) 1 (by decide +kernel) calls2 calls187

theorem calls0 : checked dataAudit root 0 328944 :=
  Audit.branch 13 335667303 (by decide +kernel) calls1

#print axioms calls0
end DemandFour.Poly.T3
