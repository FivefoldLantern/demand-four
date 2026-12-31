import Global
import Checked4
import Facts4

namespace DemandFour.Poly.T4
open Filter

theorem minimum_bound {T : Set Site} (ht : Broadcast T 4 4) :
    1/10 ≤ liminf (ratio T) atTop := by
  have h := lower (m:=m) (s:=start) (site:=site) (recv:=receiver) (t:=4)
    (a:=1) (b:=10) hCore hInput hStart hGeom hMoment hPos valid (by decide) hRatio ht
  simpa using h

#print axioms minimum_bound
end DemandFour.Poly.T4
