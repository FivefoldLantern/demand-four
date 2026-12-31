import Search.C3x62
import Search.C3x63
import Search.C3x64
import Search.C3x65
import Search.C3x66
import PolyData3
import ProofTree

namespace DemandFour.Poly.T3
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem node870 : passed m (takeYes m (takeYes m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 2) :=
  branch 0 (by decide +kernel) node868 node869

theorem node873 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 2) :=
  branch 16 (by decide +kernel) node871 node872

theorem node874 : passed m (takeYes m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) :=
  branch 2 (by decide +kernel) node870 node873

theorem node878 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 2) :=
  branch 16 (by decide +kernel) node876 node877

theorem node879 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) :=
  branch 2 (by decide +kernel) node875 node878

theorem node883 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) 2) 3) :=
  branch 4 (by decide +kernel) node881 node882

theorem node884 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) 2) :=
  branch 3 (by decide +kernel) node880 node883

theorem node886 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) :=
  branch 2 (by decide +kernel) node884 node885

theorem node890 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) 25) :=
  branch 27 (by decide +kernel) node888 node889

theorem node891 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) :=
  branch 25 (by decide +kernel) node887 node890

theorem node892 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) :=
  branch 7 (by decide +kernel) node886 node891

theorem node893 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) :=
  branch 0 (by decide +kernel) node879 node892

theorem node894 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) :=
  branch 15 (by decide +kernel) node874 node893

theorem node898 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 2) :=
  branch 16 (by decide +kernel) node896 node897

theorem node899 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) :=
  branch 2 (by decide +kernel) node895 node898

theorem node902 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) :=
  branch 2 (by decide +kernel) node900 node901

theorem node905 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) :=
  branch 25 (by decide +kernel) node903 node904

theorem node906 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) :=
  branch 7 (by decide +kernel) node902 node905

theorem node907 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) :=
  branch 0 (by decide +kernel) node899 node906

theorem node910 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) :=
  branch 25 (by decide +kernel) node908 node909

theorem node913 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) 25) :=
  branch 27 (by decide +kernel) node911 node912

theorem node915 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) :=
  branch 25 (by decide +kernel) node913 node914

theorem node916 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) :=
  branch 7 (by decide +kernel) node910 node915

theorem node919 : passed m (takeYes m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) 25) 27) :=
  branch 2 (by decide +kernel) node917 node918

theorem node921 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) 25) :=
  branch 27 (by decide +kernel) node919 node920

theorem node923 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) 7) :=
  branch 25 (by decide +kernel) node921 node922

theorem node925 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) 0) :=
  branch 7 (by decide +kernel) node923 node924

theorem node926 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) 15) :=
  branch 0 (by decide +kernel) node916 node925

theorem node927 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) 13) :=
  branch 15 (by decide +kernel) node907 node926

theorem node928 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m start 14) 5) 6) 26) 28) 1) :=
  branch 13 (by decide +kernel) node894 node927

end DemandFour.Poly.T3
