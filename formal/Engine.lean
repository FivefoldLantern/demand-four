/-! Integer branch certificate evaluator. The branch stream carries only
split indices, subtree lengths and terminal constraint indices. -/
namespace DemandFour.Poly

def B : Nat := 2^128
def H : Nat := 2^127

structure Matrix where
  n : Nat
  rep : Nat
  q : Nat
  row : Nat → Nat
  neg : Nat → Nat
  tests : Nat → Nat × Nat
  k : Nat

structure State where
  free : Nat
  yes : Nat
  cost : Nat
  g : Nat
  d : Nat

def keep (a b : Nat) := a &&& ((B-1)*b)
def below (f d : Nat) := f - (f &&& (d/H))

def shortage (m : Matrix) (s : State) :=
  let mask := below s.free s.d
  2*m.q + H + (H*mask - keep s.d mask) % (B-1) - 2*s.cost

def leaf (m : Matrix) (s : State) (j : Nat) : Bool :=
  let gap := shortage m s
  gap == 0 || (j < m.k &&
    let pool := below s.free (s.d-gap*m.rep)
    let test := m.tests j
    (keep test.1 (s.yes+pool)) % (B-1) < test.2)

def takeNo (m : Matrix) (s : State) (i : Nat) : State :=
  ⟨s.free - B^i, s.yes, s.cost, s.g, s.d + m.neg i⟩

def takeYes (m : Matrix) (s : State) (i : Nat) : State :=
  ⟨s.free - B^i, s.yes + B^i, s.cost + s.g / B^i % B - H,
    s.g + m.row i - H*m.rep, s.d + m.neg i + 2*m.row i - B*m.rep⟩

inductive Tree
  | stop (row : Nat)
  | fork (key : Nat) (yes no : Tree)

def run (m : Matrix) : Tree → State → Bool
  | .stop j,s => leaf m s j
  | .fork i l r,s =>
    i < m.n && s.free / B^i % B == 1 &&
    run m l (takeYes m s i) && run m r (takeNo m s i)

/-- One byte at a leaf, three bytes for a fork including a two-byte left span. -/
def read : Nat → Nat → Tree
  | 0, _ => .stop 255
  | fuel+1, u =>
    if u%256 < 128 then
      let len := (u/256)%65536
      let body := u/16777216
      .fork (u%256) (read fuel (body % (256^len))) (read fuel (body / (256^len)))
    else .stop (u%256-128)

end DemandFour.Poly
