import Checked3Part0
import Checked3Part1
import Checked3Part2
import Checked3Part3
import Checked3Part4
import Checked3Part5
import Checked3Part6
import Checked3Part7
import Checked3Part8
import Checked3Part9
import Checked3Part10
import Checked3Part11
import Checked3Part12

namespace DemandFour.Poly.T3
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem node270 : passed m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) :=
  branch 29 (by decide +kernel) node216 node269

theorem node271 : passed m (takeNo m (takeNo m (takeYes m start 14) 17) 7) :=
  branch 9 (by decide +kernel) node171 node270

theorem node272 : passed m (takeNo m (takeYes m start 14) 17) :=
  branch 7 (by decide +kernel) node126 node271

theorem node273 : passed m (takeYes m start 14) :=
  branch 17 (by decide +kernel) node73 node272

theorem node480 : passed m (takeNo m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) :=
  branch 8 (by decide +kernel) node394 node479

theorem node481 : passed m (takeNo m (takeYes m (takeNo m start 14) 5) 16) :=
  branch 6 (by decide +kernel) node353 node480

theorem node482 : passed m (takeYes m (takeNo m start 14) 5) :=
  branch 16 (by decide +kernel) node332 node481

theorem node650 : passed m (takeNo m (takeYes m (takeNo m (takeNo m start 14) 5) 6) 15) :=
  branch 7 (by decide +kernel) node540 node649

theorem node651 : passed m (takeYes m (takeNo m (takeNo m start 14) 5) 6) :=
  branch 15 (by decide +kernel) node523 node650

theorem node805 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 15) :=
  branch 7 (by decide +kernel) node735 node804

theorem node806 : passed m (takeYes m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) :=
  branch 15 (by decide +kernel) node700 node805

theorem node929 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) :=
  branch 1 (by decide +kernel) node867 node928

theorem node1074 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) :=
  branch 1 (by decide +kernel) node1022 node1073

theorem node1075 : passed m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) :=
  branch 28 (by decide +kernel) node929 node1074

theorem node1076 : passed m (takeNo m (takeNo m (takeNo m start 14) 5) 6) :=
  branch 26 (by decide +kernel) node806 node1075

theorem node1077 : passed m (takeNo m (takeNo m start 14) 5) :=
  branch 6 (by decide +kernel) node651 node1076

theorem node1078 : passed m (takeNo m start 14) :=
  branch 5 (by decide +kernel) node482 node1077

theorem node1079 : passed m start :=
  branch 14 (by decide +kernel) node273 node1078

theorem valid : passed m start := node1079
#print axioms valid

end DemandFour.Poly.T3
