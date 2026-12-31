import Search.C3x6
import Search.C3x7
import Search.C3x8
import Search.C3x9
import Search.C3x10
import Search.C3x11
import Search.C3x12
import PolyData3
import ProofTree

namespace DemandFour.Poly.T3
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem node81 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 1) 0) 5) 6) 2) :=
  branch 3 (by decide +kernel) node79 node80

theorem node82 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 1) 0) 5) 6) :=
  branch 2 (by decide +kernel) node78 node81

theorem node83 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 1) 0) 5) :=
  branch 6 (by decide +kernel) node77 node82

theorem node84 : passed m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 1) 0) :=
  branch 5 (by decide +kernel) node76 node83

theorem node85 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 1) :=
  branch 0 (by decide +kernel) node75 node84

theorem node86 : passed m (takeYes m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) :=
  branch 1 (by decide +kernel) node74 node85

theorem node91 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 23) 11) :=
  branch 12 (by decide +kernel) node89 node90

theorem node92 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 23) :=
  branch 11 (by decide +kernel) node88 node91

theorem node93 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) :=
  branch 23 (by decide +kernel) node87 node92

theorem node99 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 3) 19) 0) :=
  branch 29 (by decide +kernel) node97 node98

theorem node100 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 3) 19) :=
  branch 0 (by decide +kernel) node96 node99

theorem node101 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 3) :=
  branch 19 (by decide +kernel) node95 node100

theorem node102 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) :=
  branch 3 (by decide +kernel) node94 node101

theorem node108 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 35) 3) 19) 0) :=
  branch 29 (by decide +kernel) node106 node107

theorem node109 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 35) 3) 19) :=
  branch 0 (by decide +kernel) node105 node108

theorem node110 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 35) 3) :=
  branch 19 (by decide +kernel) node104 node109

theorem node111 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 35) :=
  branch 3 (by decide +kernel) node103 node110

theorem node115 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 35) 37) 3) :=
  branch 19 (by decide +kernel) node113 node114

theorem node116 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 35) 37) :=
  branch 3 (by decide +kernel) node112 node115

theorem node120 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 35) 37) 3) :=
  branch 4 (by decide +kernel) node118 node119

theorem node121 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 35) 37) :=
  branch 3 (by decide +kernel) node117 node120

theorem node122 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) 35) :=
  branch 37 (by decide +kernel) node116 node121

theorem node123 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) 11) :=
  branch 35 (by decide +kernel) node111 node122

theorem node124 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) 9) :=
  branch 11 (by decide +kernel) node102 node123

theorem node125 : passed m (takeNo m (takeYes m (takeNo m (takeYes m start 14) 17) 7) 21) :=
  branch 9 (by decide +kernel) node93 node124

theorem node126 : passed m (takeYes m (takeNo m (takeYes m start 14) 17) 7) :=
  branch 21 (by decide +kernel) node86 node125

theorem node135 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 3) 0) 11) 2) 4) 15) :=
  branch 19 (by decide +kernel) node133 node134

theorem node136 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 3) 0) 11) 2) 4) :=
  branch 15 (by decide +kernel) node132 node135

theorem node137 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 3) 0) 11) 2) :=
  branch 4 (by decide +kernel) node131 node136

theorem node138 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 3) 0) 11) :=
  branch 2 (by decide +kernel) node130 node137

theorem node139 : passed m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 3) 0) :=
  branch 11 (by decide +kernel) node129 node138

theorem node140 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 3) :=
  branch 0 (by decide +kernel) node128 node139

theorem node141 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) :=
  branch 3 (by decide +kernel) node127 node140

theorem node146 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 3) 15) :=
  branch 5 (by decide +kernel) node144 node145

theorem node147 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 3) :=
  branch 15 (by decide +kernel) node143 node146

theorem node148 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) :=
  branch 3 (by decide +kernel) node142 node147

theorem node154 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 5) 3) 15) 6) :=
  branch 11 (by decide +kernel) node152 node153

theorem node155 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 5) 3) 15) :=
  branch 6 (by decide +kernel) node151 node154

theorem node156 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 5) 3) :=
  branch 15 (by decide +kernel) node150 node155

theorem node157 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 5) :=
  branch 3 (by decide +kernel) node149 node156

theorem node161 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 5) 6) 3) :=
  branch 15 (by decide +kernel) node159 node160

theorem node162 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 5) 6) :=
  branch 3 (by decide +kernel) node158 node161

theorem node166 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 5) 6) 2) :=
  branch 3 (by decide +kernel) node164 node165

theorem node167 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 5) 6) :=
  branch 2 (by decide +kernel) node163 node166

theorem node168 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) 5) :=
  branch 6 (by decide +kernel) node162 node167

theorem node169 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) 0) :=
  branch 5 (by decide +kernel) node157 node168

theorem node170 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 1) :=
  branch 0 (by decide +kernel) node148 node169

theorem node171 : passed m (takeYes m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) :=
  branch 1 (by decide +kernel) node141 node170

end DemandFour.Poly.T3
