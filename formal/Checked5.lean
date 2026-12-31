import Checked5Part0
import Checked5Part1
import Checked5Part2
import Checked5Part3
import Checked5Part4
import Checked5Part5
import Checked5Part6
import Checked5Part7
import Checked5Part8
import Checked5Part9
import Checked5Part10
import Checked5Part11
import Checked5Part12
import Checked5Part13
import Checked5Part14
import Checked5Part15

namespace DemandFour.Poly.T5
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem node625 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) 5) 8) 9) 12) 6) 7) 10) 11) 13) :=
  branch 18 (by decide +kernel) node311 node624

theorem node626 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) 5) 8) 9) 12) 6) 7) 10) 11) :=
  branch 13 (by decide +kernel) node176 node625

theorem node627 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) 5) 8) 9) 12) 6) 7) 10) :=
  branch 11 (by decide +kernel) node13 node626

theorem node628 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) 5) 8) 9) 12) 6) 7) :=
  branch 10 (by decide +kernel) node12 node627

theorem node629 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) 5) 8) 9) 12) 6) :=
  branch 7 (by decide +kernel) node11 node628

theorem node630 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) 5) 8) 9) 12) :=
  branch 6 (by decide +kernel) node10 node629

theorem node631 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) 5) 8) 9) :=
  branch 12 (by decide +kernel) node9 node630

theorem node632 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) 5) 8) :=
  branch 9 (by decide +kernel) node8 node631

theorem node633 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) 5) :=
  branch 8 (by decide +kernel) node7 node632

theorem node634 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) 4) :=
  branch 5 (by decide +kernel) node6 node633

theorem node635 : passed m (takeNo m (takeNo m (takeNo m (takeNo m start 0) 1) 2) 3) :=
  branch 4 (by decide +kernel) node5 node634

theorem node636 : passed m (takeNo m (takeNo m (takeNo m start 0) 1) 2) :=
  branch 3 (by decide +kernel) node4 node635

theorem node637 : passed m (takeNo m (takeNo m start 0) 1) :=
  branch 2 (by decide +kernel) node3 node636

theorem node638 : passed m (takeNo m start 0) :=
  branch 1 (by decide +kernel) node2 node637

theorem node639 : passed m start :=
  branch 0 (by decide +kernel) node1 node638

theorem valid : passed m start := node639
#print axioms valid

end DemandFour.Poly.T5
