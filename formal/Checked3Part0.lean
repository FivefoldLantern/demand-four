import Search.C3x0
import Search.C3x1
import Search.C3x2
import Search.C3x3
import Search.C3x4
import Search.C3x5
import PolyData3
import ProofTree

namespace DemandFour.Poly.T3
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem node4 : passed m (takeNo m (takeYes m (takeYes m (takeYes m (takeYes m start 14) 17) 20) 23) 1) :=
  branch 0 (by decide +kernel) node2 node3

theorem node5 : passed m (takeYes m (takeYes m (takeYes m (takeYes m start 14) 17) 20) 23) :=
  branch 1 (by decide +kernel) node1 node4

theorem node10 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeYes m start 14) 17) 20) 23) 11) 12) 37) :=
  branch 4 (by decide +kernel) node8 node9

theorem node13 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeYes m start 14) 17) 20) 23) 11) 12) 37) :=
  branch 39 (by decide +kernel) node11 node12

theorem node14 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeYes m start 14) 17) 20) 23) 11) 12) :=
  branch 37 (by decide +kernel) node10 node13

theorem node15 : passed m (takeNo m (takeNo m (takeYes m (takeYes m (takeYes m start 14) 17) 20) 23) 11) :=
  branch 12 (by decide +kernel) node7 node14

theorem node16 : passed m (takeNo m (takeYes m (takeYes m (takeYes m start 14) 17) 20) 23) :=
  branch 11 (by decide +kernel) node6 node15

theorem node17 : passed m (takeYes m (takeYes m (takeYes m start 14) 17) 20) :=
  branch 23 (by decide +kernel) node5 node16

theorem node20 : passed m (takeYes m (takeYes m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 22) :=
  branch 10 (by decide +kernel) node18 node19

theorem node25 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 22) 10) 12) :=
  branch 36 (by decide +kernel) node23 node24

theorem node26 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 22) 10) :=
  branch 12 (by decide +kernel) node22 node25

theorem node27 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 22) :=
  branch 10 (by decide +kernel) node21 node26

theorem node28 : passed m (takeYes m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) :=
  branch 22 (by decide +kernel) node20 node27

theorem node31 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 2) :=
  branch 16 (by decide +kernel) node29 node30

theorem node37 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 2) 0) 6) 1) :=
  branch 3 (by decide +kernel) node35 node36

theorem node38 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 2) 0) 6) :=
  branch 1 (by decide +kernel) node34 node37

theorem node39 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 2) 0) :=
  branch 6 (by decide +kernel) node33 node38

theorem node40 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 2) :=
  branch 0 (by decide +kernel) node32 node39

theorem node41 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) :=
  branch 2 (by decide +kernel) node31 node40

theorem node45 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 22) 2) :=
  branch 0 (by decide +kernel) node43 node44

theorem node46 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 22) :=
  branch 2 (by decide +kernel) node42 node45

theorem node50 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 22) 12) :=
  branch 36 (by decide +kernel) node48 node49

theorem node51 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 22) :=
  branch 12 (by decide +kernel) node47 node50

theorem node52 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) :=
  branch 22 (by decide +kernel) node46 node51

theorem node55 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 36) 2) :=
  branch 16 (by decide +kernel) node53 node54

theorem node58 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 36) 2) :=
  branch 16 (by decide +kernel) node56 node57

theorem node59 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 36) :=
  branch 2 (by decide +kernel) node55 node58

theorem node63 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 36) 2) 16) :=
  branch 18 (by decide +kernel) node61 node62

theorem node64 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 36) 2) :=
  branch 16 (by decide +kernel) node60 node63

theorem node67 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 36) 2) :=
  branch 4 (by decide +kernel) node65 node66

theorem node68 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) 36) :=
  branch 2 (by decide +kernel) node64 node67

theorem node69 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) 34) :=
  branch 36 (by decide +kernel) node59 node68

theorem node70 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) 10) :=
  branch 34 (by decide +kernel) node52 node69

theorem node71 : passed m (takeNo m (takeNo m (takeYes m (takeYes m start 14) 17) 20) 8) :=
  branch 10 (by decide +kernel) node41 node70

theorem node72 : passed m (takeNo m (takeYes m (takeYes m start 14) 17) 20) :=
  branch 8 (by decide +kernel) node28 node71

theorem node73 : passed m (takeYes m (takeYes m start 14) 17) :=
  branch 20 (by decide +kernel) node17 node72

end DemandFour.Poly.T3
