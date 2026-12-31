import Search.C3x33
import Search.C3x34
import Search.C3x35
import Search.C3x36
import Search.C3x37
import Search.C3x38
import PolyData3
import ProofTree

namespace DemandFour.Poly.T3
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem node398 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) :=
  branch 0 (by decide +kernel) node396 node397

theorem node399 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) :=
  branch 2 (by decide +kernel) node395 node398

theorem node406 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) 7) 3) 4) :=
  branch 13 (by decide +kernel) node404 node405

theorem node407 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) 7) 3) :=
  branch 4 (by decide +kernel) node403 node406

theorem node408 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) 7) :=
  branch 3 (by decide +kernel) node402 node407

theorem node409 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) :=
  branch 7 (by decide +kernel) node401 node408

theorem node410 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) :=
  branch 0 (by decide +kernel) node400 node409

theorem node415 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) 7) 10) :=
  branch 26 (by decide +kernel) node413 node414

theorem node416 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) 7) :=
  branch 10 (by decide +kernel) node412 node415

theorem node417 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) :=
  branch 7 (by decide +kernel) node411 node416

theorem node421 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) 7) 10) :=
  branch 26 (by decide +kernel) node419 node420

theorem node423 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) 7) :=
  branch 10 (by decide +kernel) node421 node422

theorem node424 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) 0) :=
  branch 7 (by decide +kernel) node418 node423

theorem node425 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) 2) :=
  branch 0 (by decide +kernel) node417 node424

theorem node426 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 1) :=
  branch 2 (by decide +kernel) node410 node425

theorem node427 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) :=
  branch 1 (by decide +kernel) node399 node426

theorem node430 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) :=
  branch 2 (by decide +kernel) node428 node429

theorem node437 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 3) 13) 15) :=
  branch 25 (by decide +kernel) node435 node436

theorem node438 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 3) 13) :=
  branch 15 (by decide +kernel) node434 node437

theorem node439 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 3) :=
  branch 13 (by decide +kernel) node433 node438

theorem node443 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 3) 4) :=
  branch 13 (by decide +kernel) node441 node442

theorem node444 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 3) :=
  branch 4 (by decide +kernel) node440 node443

theorem node445 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) :=
  branch 3 (by decide +kernel) node439 node444

theorem node446 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) :=
  branch 7 (by decide +kernel) node432 node445

theorem node447 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) :=
  branch 0 (by decide +kernel) node431 node446

theorem node450 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) :=
  branch 0 (by decide +kernel) node448 node449

theorem node451 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) :=
  branch 2 (by decide +kernel) node447 node450

theorem node452 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) :=
  branch 1 (by decide +kernel) node430 node451

theorem node456 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) :=
  branch 0 (by decide +kernel) node454 node455

theorem node457 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) :=
  branch 2 (by decide +kernel) node453 node456

theorem node464 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 10) 3) 4) :=
  branch 13 (by decide +kernel) node462 node463

theorem node465 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 10) 3) :=
  branch 4 (by decide +kernel) node461 node464

theorem node466 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 10) :=
  branch 3 (by decide +kernel) node460 node465

theorem node469 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 10) 26) :=
  branch 18 (by decide +kernel) node467 node468

theorem node471 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) 10) :=
  branch 26 (by decide +kernel) node469 node470

theorem node472 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) 7) :=
  branch 10 (by decide +kernel) node466 node471

theorem node473 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) 0) :=
  branch 7 (by decide +kernel) node459 node472

theorem node474 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) 2) :=
  branch 0 (by decide +kernel) node458 node473

theorem node476 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) 1) :=
  branch 2 (by decide +kernel) node474 node475

theorem node477 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) 30) :=
  branch 1 (by decide +kernel) node457 node476

theorem node478 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) 28) :=
  branch 30 (by decide +kernel) node452 node477

theorem node479 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 8) :=
  branch 28 (by decide +kernel) node427 node478

end DemandFour.Poly.T3
