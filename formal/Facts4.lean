import PolyData4
import Facts

namespace DemandFour.Poly.T4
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
  | 41 => (5,0)
  | 42 => (4,-1)
  | 43 => (4,1)
  | 44 => (3,-2)
  | 45 => (3,2)
  | 46 => (2,-3)
  | 47 => (2,3)
  | 48 => (1,-4)
  | 49 => (1,4)
  | 50 => (0,-5)
  | 51 => (0,5)
  | 52 => (-1,-4)
  | 53 => (-1,4)
  | 54 => (-2,-3)
  | 55 => (-2,3)
  | 56 => (-3,-2)
  | 57 => (-3,2)
  | 58 => (-4,-1)
  | 59 => (-4,1)
  | 60 => (-5,0)
  | 61 => (6,0)
  | 62 => (5,-1)
  | 63 => (5,1)
  | 64 => (4,-2)
  | 65 => (4,2)
  | 66 => (3,-3)
  | 67 => (3,3)
  | 68 => (2,-4)
  | 69 => (2,4)
  | 70 => (1,-5)
  | 71 => (1,5)
  | 72 => (0,-6)
  | 73 => (0,6)
  | 74 => (-1,-5)
  | 75 => (-1,5)
  | 76 => (-2,-4)
  | 77 => (-2,4)
  | 78 => (-3,-3)
  | 79 => (-3,3)
  | 80 => (-4,-2)
  | 81 => (-4,2)
  | 82 => (-5,-1)
  | 83 => (-5,1)
  | 84 => (-6,0)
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
  | _ => (0,0)

theorem hCore : core problem = true := by decide +kernel
theorem hInput : input m start = true := by decide +kernel
theorem hStart : initial m start = true := by decide +kernel
theorem hGeom : geometry problem 4 site receiver = true := by decide +kernel
theorem hMoment : moment problem site = 0 := by decide +kernel
theorem hRatio : (problem.q:ℤ)*10 = fast problem.n problem.c * 1 := by decide +kernel
theorem hPos : 0 < problem.q := by decide +kernel

#print axioms hCore
#print axioms hInput
#print axioms hStart
#print axioms hGeom
#print axioms hMoment
#print axioms hRatio
#print axioms hPos
end DemandFour.Poly.T4
