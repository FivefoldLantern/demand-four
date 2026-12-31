import PolyData3
import Facts

namespace DemandFour.Poly.T3
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def problem := instanceOf m start
def site : ℕ → Site
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (0,-1)
  | 3 => (0,1)
  | 4 => (-1,0)
  | 5 => (2,0)
  | 6 => (1,-1)
  | 7 => (1,1)
  | 8 => (0,-2)
  | 9 => (0,2)
  | 10 => (-1,-1)
  | 11 => (-1,1)
  | 12 => (-2,0)
  | 13 => (3,0)
  | 14 => (2,-1)
  | 15 => (2,1)
  | 16 => (1,-2)
  | 17 => (1,2)
  | 18 => (0,-3)
  | 19 => (0,3)
  | 20 => (-1,-2)
  | 21 => (-1,2)
  | 22 => (-2,-1)
  | 23 => (-2,1)
  | 24 => (-3,0)
  | 25 => (4,0)
  | 26 => (3,-1)
  | 27 => (3,1)
  | 28 => (2,-2)
  | 29 => (2,2)
  | 30 => (1,-3)
  | 31 => (1,3)
  | 32 => (0,-4)
  | 33 => (0,4)
  | 34 => (-1,-3)
  | 35 => (-1,3)
  | 36 => (-2,-2)
  | 37 => (-2,2)
  | 38 => (-3,-1)
  | 39 => (-3,1)
  | 40 => (-4,0)
  | _ => (0,0)

def receiver : ℕ → Site
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (0,-1)
  | 3 => (0,1)
  | 4 => (-1,0)
  | 5 => (2,0)
  | 6 => (1,-1)
  | 7 => (1,1)
  | 8 => (0,-2)
  | 9 => (0,2)
  | 10 => (-1,-1)
  | 11 => (-1,1)
  | 12 => (-2,0)
  | 13 => (2,-1)
  | 14 => (2,1)
  | 15 => (1,-2)
  | 16 => (1,2)
  | 17 => (-1,-2)
  | 18 => (-1,2)
  | 19 => (-2,-1)
  | 20 => (-2,1)
  | _ => (0,0)

theorem hCore : core problem = true := by decide +kernel
theorem hInput : input m start = true := by decide +kernel
theorem hStart : initial m start = true := by decide +kernel
theorem hGeom : geometry problem 3 site receiver = true := by decide +kernel
theorem hMoment : moment problem site = 0 := by decide +kernel
theorem hRatio : (problem.q:ℤ)*9 = fast problem.n problem.c * 2 := by decide +kernel
theorem hPos : 0 < problem.q := by decide +kernel

#print axioms hCore
#print axioms hInput
#print axioms hStart
#print axioms hGeom
#print axioms hMoment
#print axioms hRatio
#print axioms hPos
end DemandFour.Poly.T3
