import Global
import Checked3
import Facts3

namespace DemandFour.Poly.T3
open Filter

theorem minimum_bound {T : Set Site} (ht : Broadcast T 3 4) :
    2/9 ≤ liminf (ratio T) atTop := by
  have h := lower (m:=m) (s:=start) (site:=site) (recv:=receiver) (t:=3)
    (a:=2) (b:=9) hCore hInput hStart hGeom hMoment hPos valid (by decide) hRatio ht
  simpa using h

#print axioms minimum_bound
end DemandFour.Poly.T3
