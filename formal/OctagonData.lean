/-! Truncated squares. Vertices are kept in the infinite graph until lookup.
Directions 0,1,2,3 stand for N,E,S,W respectively. -/
namespace DemandFour.Oct
abbrev Point := Int × Int
abbrev Vertex := Point × Nat
def shift (p : Point) (u : Vertex) : Vertex := ((p.1 + u.1.1,p.2 + u.1.2),u.2)
def step : Nat → Point
  | 0 => (0,1)
  | 1 => (1,0)
  | 2 => (0,-1)
  | _ => (-1,0)
def neighbors (u : Vertex) : List Vertex :=
  [(u.1,(u.2+1)%4),(u.1,(u.2+3)%4),shift u.1 (step u.2,(u.2+2)%4)]
def ball : Nat → Vertex → List Vertex
  | 0,u => [u]
  | k+1,u => (u :: (neighbors u).flatMap (ball k)).eraseDups

structure Code where
  m : Nat
  z : Int
  word : Nat

def a : Code := ⟨31,5,0x414144840a22441188a0121141410a0⟩
def b : Code := ⟨27,4,0x010080401108001020040408201⟩
def residue (c : Code) (p : Point) : Nat := ((p.1+c.z*p.2) % c.m).toNat
def bit (c : Code) (h j : Nat) : Bool :=
  (c.word >>> (4*(c.m-1-h)+j)) % 2 == 1
def tower (c : Code) (u : Vertex) := bit c (residue c u.1) u.2

/-- Sum the number of distinct towers reachable in at most k edges over
0 ≤ k < t. Thus each tower at distance d contributes max(t-d,0). -/
def signal (c : Code) (t : Nat) (p : Point) (j : Nat) :=
  ((List.range t).map fun k =>
    ((ball k ((0,0),j)).filter (fun u => tower c (shift p u))).length).sum
def census (c : Code) :=
  (List.range c.m).flatMap fun h => (List.range 4).map fun j => (h,j)
def signals (c : Code) (t : Nat) :=
  (census c).map fun hj => signal c t (hj.1,0) hj.2
def pop (c : Code) := ((census c).filter fun hj => bit c hj.1 hj.2).length
def summary (c : Code) (t : Nat) :=
  let s := signals c t
  (pop c, s.length, s.all (fun x => 3 ≤ x), ([3,4,5,6] : List Nat).map fun x => s.count x)

set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem first_table : summary a 3 = (30,124,true,[78,44,2,0]) := by decide +kernel
theorem second_table : summary b 4 = (13,108,true,[46,46,15,1]) := by decide +kernel
#print axioms first_table
#print axioms second_table
end DemandFour.Oct
