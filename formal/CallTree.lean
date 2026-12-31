import Engine
/-! Counting visits in the ordered, multiway search used in verify.py.
The separate binary proof of the polynomial inequalities does not depend
on this audit. Each internal node checks the entire choice mask, including
the first-row tie break. A leaf may give any one violated row as a hint. -/
namespace DemandFour.Poly.Audit

structure Data where
  m : Matrix
  mono : Bool
  lanes : Nat
  ones : Nat
  twos : Nat
  threes : Nat
  fours : Nat
  gain : Nat → Nat

structure Pos where
  st : State
  need : Nat

def yes (d : Data) (p : Pos) (i : Nat) : Pos :=
  ⟨takeYes d.m p.st i, p.need - d.gain i⟩

def no (d : Data) (p : Pos) (i : Nat) : Pos :=
  ⟨takeNo d.m p.st i, p.need⟩

def gap (d : Data) (s : State) :=
  if d.mono then d.m.q + H/2 - s.cost else shortage d.m s

def pool (d : Data) (s : State) (g : Nat) :=
  below s.free ((if d.mono then s.g else s.d) - g*d.m.rep)

def pruned (d : Data) (s : State) (j : Nat) :=
  let g := gap d s
  g == 0 || (j < d.m.k &&
    let row := d.m.tests j
    (keep row.1 (s.yes + pool d s g)) % (B-1) < row.2)

/-- Count bits independently in each 128-bit lane. Within each byte
the three stages sum pairs, nibbles, then whole bytes. Convolution by
sixteen base-256 ones gathers the result in the high byte. -/
def counts (r x : Nat) :=
  let z := x - ((x >>> 1) &&& (r*((B-1)/3)))
  let w := r*((B-1)/5)
  let y := (z &&& w) + ((z >>> 2) &&& w)
  let v := (y + (y >>> 4)) &&& (r*((B-1)/17))
  ((v*((B-1)/255)) >>> 120) &&& (127*r)

/-- Return one plus the branch mask, or zero on a bad row hint.
Bit i of a pool is obtained by reducing its sparse mask modulo 2^127-1,
since 2^128 is congruent to 2. For each constraint, need is its remaining
deficit biased by 128. Counting weights truncated at four suffices. -/
def choices (d : Data) (p : Pos) (j : Nat) :=
  let g := gap d p.st
  if g == 0 then 0 else
  let r := d.lanes
  let live := (p.need-r) &&& (128*r)
  if live == 0 then
    if p.st.cost < d.m.q+H/2 then 0
    else 1 + below p.st.free p.st.d % (H-1)
  else if j < d.m.k then
    let x := pool d p.st g % (H-1) * r
    let hits := x &&& d.ones
    let n := counts r hits
    let received := n + counts r (x &&& d.twos) + counts r (x &&& d.threes)
      + counts r (x &&& d.fours)
    if ((received + 256*r - p.need) &&& (128*r)) != 128*r then 0 else
    let keys := 4*n + 128*r - p.need + 2*(128*r-live)
    let score := keys / B^j % B
    let earlier := (B^j-1)/(B-1)
    if score < 256 && ((keys + 512*r - score*r - earlier) &&& (512*r)) == 512*r
    then 1 + hits / B^j % B else 0
  else 0

inductive Outline
  | stop (row : Nat)
  | fork (row : Nat) (branches : Outline)
  | child (index : Nat) (one rest : Outline)
  | empty

/-- Zero indicates failure. For a forest the result is one plus the
total visits to its children, so the parent is counted exactly once.
Context zero expects a node, context one an empty list of children.
A larger context is one plus the remaining mask of choices. -/
def tally (d : Data) : Outline → Pos → Nat → Nat
  | .stop j,p,c => if c == 0 && pruned d p.st j then 1 else 0
  | .fork j l,p,c =>
    let h := choices d p j
    if c == 0 && h != 0 then tally d l p h else 0
  | .empty,_,c => if c == 1 then 1 else 0
  | .child i l r,p,c =>
    if i < d.m.n && c % (2*2^i) == (1 + 2^i) % (2*2^i) && c > 1 then
      let a := tally d l (yes d p i) 0
      let b := tally d r (no d p i) (c - 2^i)
      if a != 0 && b != 0 then a+b else 0
    else 0

def readTree : Nat → Nat → Outline
  | 0,_ => .empty
  | n+1,u =>
    let b := u%256
    if b < 85 then
      let size := (u/256)%65536
      let body := u/16777216
      .child b (readTree n (body % (256^size))) (readTree n (body / (256^size)))
    else if b == 85 then .empty
    else if b < 128 then .fork (b-86) (readTree n (u/256))
    else .stop (b-128)

def checked (d : Data) (p : Pos) (c n : Nat) := ∃ u, tally d u p c = n

theorem split {d : Data} {p : Pos} {c a b : Nat} (i : Nat)
    (hi : i < d.m.n ∧ c % (2*2^i) = (1+2^i) % (2*2^i) ∧ c > 1 ∧ a ≠ 0 ∧ b ≠ 0)
    (hl : checked d (yes d p i) 0 a) (hr : checked d (no d p i) (c-2^i) b) :
    checked d p c (a+b) := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  obtain ⟨hi,hj,hc,ha,hb⟩ := hi
  exact ⟨.child i l r,by simp [tally,hi,hj,hc,hl,hr,ha,hb]⟩

theorem branch {d : Data} {p : Pos} {n : Nat} (j c : Nat)
    (hc : choices d p j = c ∧ c ≠ 0) (h : checked d p c n) :
    checked d p 0 n := by
  obtain ⟨l,hl⟩ := h
  exact ⟨.fork j l,by simp [tally,hc.1,hc.2,hl]⟩
end DemandFour.Poly.Audit
