/-! Recheck the uniform construction samples from check_examples.
An input word only proposes an ordering of offsets in the radius-(a+1)
diamond. Its base-8192 digits are row-major square positions.
The check consumes exactly 1+2r(r+1) digits, rejects repeats and points
outside the diamond, and groups by strictly increasing matrix residue.
Each complete group must have weight 4 or 5. -/
namespace DemandFour.Samples

def side (a : Nat) := 2*a+3
def modulus (a : Nat) := (a+1)^2 + (a-1)^2

def radius (a q : Nat) :=
  let x := q / side a
  let y := q % side a
  (x-(a+1)) + (a+1-x) + (y-(a+1)) + (a+1-y)

/-- Positive key, reserving zero for the beginning of the stream. -/
def key (a q : Nat) :=
  let x : Int := (q / side a : Nat) - (a+1 : Int)
  let y : Int := (q % side a : Nat) - (a+1 : Int)
  let b : Int := a+1
  let c : Int := (a:Int)-1
  let D := modulus a
  1 + D * ((b*x+c*y)%D).toNat + ((-c*x+b*y)%D).toNat

def scan (a : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,u,_,_,w,n,f =>
    u == 0 && (w == 4 || w == 5) && n == modulus a && f + (if w == 5 then 1 else 0) == 4
  | k+1,u,seen,last,w,n,f =>
    let q := u % 8192
    let r := radius a q
    let z := key a q
    if r > a+1 || (seen >>> q) % 2 != 0 || z < last then false else
    let weight := min 4 (a+2-r)
    if z == last then scan a k (u/8192) (seen + 2^q) z (w+weight) n f
    else if last == 0 || w == 4 || w == 5 then
      scan a k (u/8192) (seen + 2^q) z weight (n+1) (f + (if w == 5 then 1 else 0))
    else false

def checked (a u : Nat) :=
  scan a (1+2*(a+1)*(a+2)) u 0 0 0 0 0

end DemandFour.Samples
