import TipSearch

/-! The walk in TipSearch already certifies the bound and the alternatives.
Here we retain each visited multiset as in check_tips. A base-16 digit per
profile suffices, since at most ten profiles occur on any explored path. -/
namespace DemandFour.Tips
set_option maxHeartbeats 0
set_option maxRecDepth 64000

def profileIds :=
  ((List.range 25).flatMap fun i => (candidates i).map Prod.fst).eraseDups

def kind (us : List Nat) : Nat :=
  if (us.contains 130 && us.contains 201) || (us.contains 70 && us.contains 141)
  then 1 else if forced us then 2 else 3

def visited : Nat → Nat → List Nat → Nat → List Nat
  | 0,s,_,_ => if 4 < hits s then [] else [3]
  | n+1,s,us,key =>
    if 4 < hits s then [] else
    let i := first 25 s
    if i = 25 then [4*key + (if hits s = 4 then kind us else 3)] else
    4*key :: (candidates i).flatMap fun p =>
      if !repeatable p.1 && us.contains p.1 then []
      else visited n (s+p.2) (p.1::us) (key + 16^p.1)

def dedup : Nat → List Nat → List Nat
  | 0,xs => xs.eraseDups
  | n+1,xs =>
    let pair := xs.partition fun x => x % 65521 / 2^n % 2 == 0
    dedup n pair.1 ++ dedup n pair.2

def registry := dedup 9 (visited 10 initial [] 0)
def census := (profileIds.length, registry.length,
  ([0,1,2,3] : List Nat).map fun k => (registry.filter fun x => x % 4 == k).length)

theorem tip_census : census = (101,1163,[1149,12,2,0]) := by decide +kernel
#print axioms tip_census
end DemandFour.Tips
