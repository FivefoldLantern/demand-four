import Search.C3x73
import Search.C3x74
import Search.C3x75
import Search.C3x76
import PolyData3
import ProofTree

namespace DemandFour.Poly.T3
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem node1027 : passed m (takeNo m (takeNo m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 13) 15) 0) :=
  branch 7 (by decide +kernel) node1025 node1026

theorem node1028 : passed m (takeNo m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 13) 15) :=
  branch 0 (by decide +kernel) node1024 node1027

theorem node1029 : passed m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 13) :=
  branch 15 (by decide +kernel) node1023 node1028

theorem node1032 : passed m (takeYes m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 13) 15) :=
  branch 0 (by decide +kernel) node1030 node1031

theorem node1034 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 13) :=
  branch 15 (by decide +kernel) node1032 node1033

theorem node1035 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) :=
  branch 13 (by decide +kernel) node1029 node1034

theorem node1040 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 0) 7) 8) :=
  branch 10 (by decide +kernel) node1038 node1039

theorem node1041 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 0) 7) :=
  branch 8 (by decide +kernel) node1037 node1040

theorem node1042 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 0) :=
  branch 7 (by decide +kernel) node1036 node1041

theorem node1046 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 0) 7) 8) 10) :=
  branch 13 (by decide +kernel) node1044 node1045

theorem node1048 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 0) 7) 8) :=
  branch 10 (by decide +kernel) node1046 node1047

theorem node1049 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 0) 7) :=
  branch 8 (by decide +kernel) node1043 node1048

theorem node1051 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) 0) :=
  branch 7 (by decide +kernel) node1049 node1050

theorem node1052 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 16) :=
  branch 0 (by decide +kernel) node1042 node1051

theorem node1053 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) :=
  branch 16 (by decide +kernel) node1035 node1052

theorem node1057 : passed m (takeNo m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 13) 16) 0) 7) :=
  branch 8 (by decide +kernel) node1055 node1056

theorem node1058 : passed m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 13) 16) 0) :=
  branch 7 (by decide +kernel) node1054 node1057

theorem node1061 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 13) 16) 0) :=
  branch 7 (by decide +kernel) node1059 node1060

theorem node1062 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 13) 16) :=
  branch 0 (by decide +kernel) node1058 node1061

theorem node1064 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 13) :=
  branch 16 (by decide +kernel) node1062 node1063

theorem node1067 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 13) 15) 0) :=
  branch 7 (by decide +kernel) node1065 node1066

theorem node1069 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 13) 15) :=
  branch 0 (by decide +kernel) node1067 node1068

theorem node1071 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) 13) :=
  branch 15 (by decide +kernel) node1069 node1070

theorem node1072 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 2) :=
  branch 13 (by decide +kernel) node1064 node1071

theorem node1073 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) :=
  branch 2 (by decide +kernel) node1053 node1072

end DemandFour.Poly.T3
