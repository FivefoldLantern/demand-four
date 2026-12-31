import Global
import Checked5
import Facts5

namespace DemandFour.Poly.T5
open Filter

theorem minimum_bound {T : Set Site} (ht : Broadcast T 5 4) :
    1/20 ≤ liminf (ratio T) atTop := by
  have h := lower (m:=m) (s:=start) (site:=site) (recv:=receiver) (t:=5)
    (a:=1) (b:=20) hCore hInput hStart hGeom hMoment hPos valid (by decide) hRatio ht
  simpa using h

#print axioms minimum_bound
end DemandFour.Poly.T5
