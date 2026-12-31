import Search.C3x26
import Search.C3x27
import Search.C3x28
import Search.C3x29
import Search.C3x30
import Search.C3x31
import Search.C3x32
import PolyData3
import ProofTree

namespace DemandFour.Poly.T3
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem node360 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 10) 3) :=
  branch 4 (by decide +kernel) node358 node359

theorem node361 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 10) :=
  branch 3 (by decide +kernel) node357 node360

theorem node362 : passed m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) :=
  branch 10 (by decide +kernel) node356 node361

theorem node363 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) :=
  branch 0 (by decide +kernel) node355 node362

theorem node364 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) :=
  branch 2 (by decide +kernel) node354 node363

theorem node370 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 7) 3) :=
  branch 4 (by decide +kernel) node368 node369

theorem node371 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 7) :=
  branch 3 (by decide +kernel) node367 node370

theorem node372 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) :=
  branch 7 (by decide +kernel) node366 node371

theorem node373 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) :=
  branch 0 (by decide +kernel) node365 node372

theorem node378 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 7) 10) :=
  branch 26 (by decide +kernel) node376 node377

theorem node379 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 7) :=
  branch 10 (by decide +kernel) node375 node378

theorem node380 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) :=
  branch 7 (by decide +kernel) node374 node379

theorem node383 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 7) :=
  branch 10 (by decide +kernel) node381 node382

theorem node387 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 7) 10) 26) :=
  branch 28 (by decide +kernel) node385 node386

theorem node389 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 7) 10) :=
  branch 26 (by decide +kernel) node387 node388

theorem node390 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) 7) :=
  branch 10 (by decide +kernel) node384 node389

theorem node391 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) 0) :=
  branch 7 (by decide +kernel) node383 node390

theorem node392 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) 2) :=
  branch 0 (by decide +kernel) node380 node391

theorem node393 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 1) :=
  branch 2 (by decide +kernel) node373 node392

theorem node394 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) :=
  branch 1 (by decide +kernel) node364 node393

theorem node489 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 2) 3) 4) :=
  branch 7 (by decide +kernel) node487 node488

theorem node490 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 2) 3) :=
  branch 4 (by decide +kernel) node486 node489

theorem node491 : passed m (takeNo m (takeNo m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 2) :=
  branch 3 (by decide +kernel) node485 node490

theorem node492 : passed m (takeNo m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) :=
  branch 2 (by decide +kernel) node484 node491

theorem node493 : passed m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) :=
  branch 0 (by decide +kernel) node483 node492

theorem node500 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) 13) 25) :=
  branch 26 (by decide +kernel) node498 node499

theorem node501 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) 13) :=
  branch 25 (by decide +kernel) node497 node500

theorem node502 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) :=
  branch 13 (by decide +kernel) node496 node501

theorem node508 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) 3) 4) 8) 9) :=
  branch 10 (by decide +kernel) node506 node507

theorem node509 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) 3) 4) 8) :=
  branch 9 (by decide +kernel) node505 node508

theorem node510 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) 3) 4) :=
  branch 8 (by decide +kernel) node504 node509

theorem node511 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) 3) :=
  branch 4 (by decide +kernel) node503 node510

theorem node515 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) 3) 4) 8) :=
  branch 9 (by decide +kernel) node513 node514

theorem node516 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) 3) 4) :=
  branch 8 (by decide +kernel) node512 node515

theorem node518 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) 3) :=
  branch 4 (by decide +kernel) node516 node517

theorem node519 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) 2) :=
  branch 3 (by decide +kernel) node511 node518

theorem node520 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) 7) :=
  branch 2 (by decide +kernel) node502 node519

theorem node521 : passed m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) 0) :=
  branch 7 (by decide +kernel) node495 node520

theorem node522 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 1) :=
  branch 0 (by decide +kernel) node494 node521

theorem node523 : passed m (takeYes m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) :=
  branch 1 (by decide +kernel) node493 node522

theorem node530 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 7) 1) 13) 0) 25) 26) :=
  branch 27 (by decide +kernel) node528 node529

theorem node531 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 7) 1) 13) 0) 25) :=
  branch 26 (by decide +kernel) node527 node530

theorem node534 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 7) 1) 13) 0) 25) 26) :=
  branch 27 (by decide +kernel) node532 node533

theorem node536 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 7) 1) 13) 0) 25) :=
  branch 26 (by decide +kernel) node534 node535

theorem node537 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 7) 1) 13) 0) :=
  branch 25 (by decide +kernel) node531 node536

theorem node538 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 7) 1) 13) :=
  branch 0 (by decide +kernel) node526 node537

theorem node539 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 7) 1) :=
  branch 13 (by decide +kernel) node525 node538

theorem node540 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) 7) :=
  branch 1 (by decide +kernel) node524 node539

end DemandFour.Poly.T3
