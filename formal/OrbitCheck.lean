import Facts

/-! Independent expansion of the orbit-format inputs of Table 1.
Indices use the diamond order of verify.py. The linear terms are encoded
as equal endpoints here. We count actual oriented displacements by putting
the lexicographically smaller point first, after applying each symmetry. -/
namespace DemandFour.Poly.Table

abbrev Term := ℤ × Site × Site

def first (p q : Site) := p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2)
def ordered (p q : Site) := if first p q then (p,q) else (q,p)

def action (i : ℕ) (p : Site) : Site :=
  let x := if i % 2 == 0 then p.1 else p.2
  let y := if i % 2 == 0 then p.2 else p.1
  (if i/2%2 == 0 then x else -x,if i/4%2 == 0 then y else -y)

def orbit (u : Term) :=
  (((List.range 8).map fun i => ordered (action i u.2.1) (action i u.2.2)).eraseDups).map
    fun v => (u.1,v)

def index (p : Site) :=
  let r := p.1.natAbs+p.2.natAbs
  if r == 0 then 0 else
  1 + 2*r*(r-1) + (2*((r:ℤ)-p.1).toNat - (if 0 < p.2 then 0 else 1))

def support (p : Problem) (i j : ℕ) : ℤ := if i == j then p.c i else p.b i j

def number (p : Problem) :=
  ((List.range p.n).map fun i =>
    ((List.range (i+1)).filter fun j => support p i j != 0).length).sum

def bitcount : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => if x == 0 then 0 else bitcount n (x &&& (x-1)) + 1

def collect (p : Problem) (s : ℕ → Site) : List Term → ℕ → ℕ → ℕ
  | [],_,offsets => bitcount 625 offsets
  | (c,x,y)::xs,used,offsets =>
    let i := index x
    let j := index y
    let pos := p.n * min i j + max i j
    if i < p.n && j < p.n && s i == x && s j == y &&
       c != 0 && support p i j == c && (used >>> pos) % 2 == 0 then
      collect p s xs (used + 2^pos)
        (if i == j then offsets else offsets ||| (1 <<< tag (y-x)))
    else 626

def inputSummary (p : Problem) (s : ℕ → Site) (rows : List Term) :=
  let xs := rows.flatMap orbit
  (rows.length,xs.length,number p,collect p s xs 0 0)

def localRow (p : Problem) (s : ℕ → Site) (t i : ℕ) : ℤ :=
  let total := fast t fun k => 1 + 2*(k:ℤ)*(k+1)
  let inside := fast p.n fun j => strength t (s i) (s j)
  4 - (total - inside)

def localChecks (p : Problem) (s r : ℕ → Site) (t h : ℕ) : Bool :=
  let rad := t-1+h
  let kept := (List.range p.n).filter fun i => 0 < localRow p s t i
  p.n == 1+2*rad*(rad+1) &&
  all p.n (fun i => index (s i) == i && decide (man (s i) 0 ≤ rad)) &&
  kept.length == p.k &&
  all p.k (fun j =>
    let i := kept[j]?.getD p.n
    i < p.n && s i == r j && (p.target j:ℤ) == localRow p s t i &&
    all p.n fun k => p.r j k == strength t (r j) (s k))

end DemandFour.Poly.Table
