import PolynomialLemma
import Facts5
import Checked5

namespace DemandFour.Poly.T5
open Table
set_option maxRecDepth 64000
set_option maxHeartbeats 0

def orbitRows : List Term := [
  (3336, (0, 0), (0, 0)),
  (2982, (1, 0), (1, 0)),
  (2198, (2, 0), (2, 0)),
  (2670, (1, -1), (1, -1)),
  (1220, (3, 0), (3, 0)),
  (1808, (2, -1), (2, -1)),
  (578, (4, 0), (4, 0)),
  (1022, (3, -1), (3, -1)),
  (1084, (2, -2), (2, -2)),
  (208, (5, 0), (5, 0)),
  (472, (4, -1), (4, -1)),
  (538, (3, -2), (3, -2)),
  (46, (6, 0), (6, 0)),
  (188, (5, -1), (5, -1)),
  (188, (4, -2), (4, -2)),
  (188, (3, -3), (3, -3)),
  (-48, (2, 0), (-3, -1)),
  (48, (1, -1), (6, 0)),
  (81, (1, 0), (-1, -4)),
  (15, (1, 0), (-3, -2)),
  (-94, (1, -1), (5, 1)),
  (50, (3, 0), (-1, -2)),
  (-52, (3, -1), (1, -5)),
  (15, (1, 0), (-2, -3)),
  (146, (1, -1), (-2, 2)),
  (96, (2, -1), (-1, 2)),
  (-46, (2, -1), (-1, -4)),
  (-66, (5, 0), (2, -3)),
  (-48, (4, -1), (1, -4)),
  (-31, (1, 0), (-4, -2)),
  (-17, (1, -1), (-1, 4)),
  (48, (2, -1), (0, -6)),
  (-22, (1, -1), (-1, 5)),
  (-18, (2, -1), (0, 5)),
  (40, (4, 0), (-2, -2)),
  (-46, (2, -1), (-1, 4)),
  (-22, (3, -1), (-2, 2)),
  (68, (3, -1), (0, -6)),
  (-46, (4, 0), (-6, 0)),
  (92, (5, 0), (-5, 0))]

theorem expansion :
    inputSummary problem site orbitRows = (40,255,255,24) := by
  decide +kernel

theorem local_rows : localChecks problem site receiver 5 2 = true := by decide +kernel

theorem integer_table :
    problem.n = 85 ∧ problem.k = 13 ∧ problem.q = 4088 ∧
    polynomialLemma problem site 5 2 20 1 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  exact establish hCore hInput hStart hGeom hMoment hPos valid (by decide +kernel) local_rows

#print axioms expansion
#print axioms local_rows
#print axioms integer_table
end DemandFour.Poly.T5
