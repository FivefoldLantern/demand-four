import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
The real-plane construction for demand four. In physical coordinates the
two basis vectors are (a+1, a-1) and (1-a, a+1). This file proves coverage,
injectivity, the determinant identity and the scalar comparison. The integer counting
and density comparison below disprove stabilization at demand two. The sharp
demand-four lower bound and the continuous limit are separate parts of the note.
-/

noncomputable section
namespace DemandFour

def X (a : ℝ) (i j : ℤ) : ℝ := (a+1)*i + (1-a)*j
def Y (a : ℝ) (i j : ℤ) : ℝ := (a-1)*i + (a+1)*j
def signal (a x y : ℝ) (i j : ℤ) : ℝ :=
  max (a+2 - (|x-X a i j| + |y-Y a i j|)) 0

theorem determinant (a : ℝ) :
    (a+1)*(a+1) - (1-a)*(a-1) = 2*a^2 + 2 := by ring

theorem injective (a : ℝ) (i j k l : ℤ)
    (hX : X a i j = X a k l) (hY : Y a i j = Y a k l) :
    i = k ∧ j = l := by
  have h : 0 < 2*a^2+2 := by nlinarith [sq_nonneg a]
  unfold X at hX
  unfold Y at hY
  have p : (2*a^2+2)*((i:ℝ)-k) = 0 := by
    linarith only [congrArg (fun u : ℝ => (a+1)*u) hX, congrArg (fun u : ℝ => (a-1)*u) hY]
  have q : (2*a^2+2)*((j:ℝ)-l) = 0 := by
    linarith only [congrArg (fun u : ℝ => (1-a)*u) hX, congrArg (fun u : ℝ => (a+1)*u) hY]
  exact ⟨Int.cast_injective (α := ℝ) (sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left h.ne')),
    Int.cast_injective (α := ℝ) (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left h.ne'))⟩

private def p (a u v : ℝ) : ℝ := max (a+2 - max |u| |v|) 0

private def block (a u v : ℝ) : ℝ :=
  p a u v + p a (u-2*a) (v-2) + p a (u-2) (v+2*a) + p a (u-2*a-2) (v-2+2*a)

private theorem estimate (a x y b : ℝ) (hx : |x| ≤ b) (hy : |y| ≤ b) :
    a + 2 - b ≤ p a x y :=
  le_trans (sub_le_sub_left (max_le hx hy) _) (le_max_left _ _)

private theorem east (a u v : ℝ) (ha : 2 ≤ a)
    (hu : u ≤ a+1) (hv : |v| ≤ u) : 4 ≤ block a u v := by
  have hn := (abs_le.mp hv).1
  have hp := (abs_le.mp hv).2
  have h0 : 0 ≤ u := le_trans (abs_nonneg v) hv
  have h1 := estimate a u v u (le_of_eq (abs_of_nonneg h0)) hv
  unfold block
  rcases le_total (u-2*a+2) v with h | h
  · have h2 := estimate a (u-2*a) (v-2) (2*a-u)
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    have nz : ∀ x y, 0 ≤ p a x y := fun _ _ => le_max_right _ _
    linarith only [h1, h2, nz (u-2) (v+2*a), nz (u-2*a-2) (v-2+2*a)]
  · have h2 := estimate a (u-2*a) (v-2) (2-v)
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    have h3 := estimate a (u-2) (v+2*a) (2*a+v)
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    have h4 := estimate a (u-2*a-2) (v-2+2*a) (2*a+2-u)
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    linarith only [h1,h2,h3,h4]

private theorem turn (a u v : ℝ) :
    block a u v = block a (v+2*a) (-u+2) := by
  have rot (x y : ℝ) : p a x y = p a y (-x) := by
    unfold p
    rw [abs_neg, max_comm |x|]
  unfold block
  rw [rot u v, rot (u-2*a) (v-2), rot (u-2) (v+2*a), rot (u-2*a-2) (v-2+2*a)]
  ring_nf

private theorem nearest (x : ℝ) : ∃ i : ℤ, |x - i| ≤ 1/2 := by
  refine ⟨⌊x+1/2⌋, ?_⟩
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (x+1/2), Int.lt_floor_add_one (x+1/2)]

private theorem reduce (a u v : ℝ) (ha : 2 ≤ a) :
    ∃ i j : ℤ, |u - 2*a*i - 2*j| ≤ a+1 ∧ |v - 2*i + 2*a*j| ≤ a+1 := by
  have hd : 2*(a^2+1) ≠ 0 := by nlinarith [sq_nonneg a]
  let s := (a*u+v)/(2*(a^2+1))
  let t := (u-a*v)/(2*(a^2+1))
  have hs : 2*a*s+2*t = u := by
    dsimp [s,t]
    field_simp
    ring
  have ht : 2*s-2*a*t = v := by
    dsimp [s,t]
    field_simp
    ring
  obtain ⟨i,hi⟩ := nearest s
  obtain ⟨j,hj⟩ := nearest t
  obtain ⟨hil,hir⟩ := abs_le.mp hi
  obtain ⟨hjl,hjr⟩ := abs_le.mp hj
  have nn : 0 ≤ a := by linarith
  refine ⟨i,j,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [hs,hjl,hjr,mul_le_mul_of_nonneg_left hil nn,
      mul_le_mul_of_nonneg_left hir nn]
  · rw [abs_le]
    constructor <;> linarith only [ht,hil,hir,mul_le_mul_of_nonneg_left hjl nn,
      mul_le_mul_of_nonneg_left hjr nn]

private theorem rotated (a x y : ℝ) (ha : 2 ≤ a) :
    ∃ i j : ℤ, 4 ≤ block a (x-2*a*i-2*j) (y-2*i+2*a*j) := by
  obtain ⟨i,j,hx,hy⟩ := reduce a x y ha
  let u := x-2*a*i-2*j
  let v := y-2*i+2*a*j
  change |u| ≤ a+1 at hx
  change |v| ≤ a+1 at hy
  rcases le_total |v| |u| with h | h
  · rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hx h
      exact ⟨i,j,east a u v ha hx h⟩
    · rw [abs_of_nonpos hu] at hx h
      have e := east a (-u) (-v) ha hx (by rwa [abs_neg])
      rw [turn,turn a (-v + 2*a)] at e
      refine ⟨i-1,j-1,?_⟩
      simp only [Int.cast_sub,Int.cast_one]
      dsimp [u,v] at e
      convert e using 2 <;> ring
  · rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv] at hy h
      have e := east a v (-u) ha hy (by rwa [abs_neg])
      refine ⟨i,j-1,?_⟩
      rw [turn]
      simp only [Int.cast_sub,Int.cast_one]
      dsimp [u,v] at e
      convert e using 2 <;> ring
    · rw [abs_of_nonpos hv] at hy h
      have e := east a (-v) u ha hy h
      rw [turn] at e
      refine ⟨i-1,j,?_⟩
      simp only [Int.cast_sub,Int.cast_one]
      dsimp [u,v] at e
      convert e using 2 <;> ring

private theorem norm_identity (x y : ℝ) : max |x+y| |x-y| = |x|+|y| := by
  apply le_antisymm
  · exact max_le (abs_add_le x y) (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y))
  · have h₁ := le_max_left |x+y| |x-y|
    have h₂ := le_max_right |x+y| |x-y|
    have h₃ := (abs_le.mp h₁)
    have h₄ := (abs_le.mp h₂)
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx,abs_of_nonneg hy]; linarith
    · rw [abs_of_nonneg hx,abs_of_nonpos hy]; linarith
    · rw [abs_of_nonpos hx,abs_of_nonneg hy]; linarith
    · rw [abs_of_nonpos hx,abs_of_nonpos hy]; linarith

private theorem changeCoords (a x y : ℝ) (i j : ℤ) :
    signal a x y i j = p a (x+y-2*a*i-2*j) (x-y-2*i+2*a*j) := by
  unfold signal p
  rw [← norm_identity]
  unfold X Y
  ring_nf

/-- Four distinct lattice points suffice for every real receiver. -/
theorem cover (a x y : ℝ) (ha : 2 ≤ a) :
    ∃ i j : ℤ, 4 ≤ signal a x y i j + signal a x y (i+1) j +
      signal a x y i (j+1) + signal a x y (i+1) (j+1) := by
  obtain ⟨i,j,h⟩ := rotated a (x+y) (x-y) ha
  refine ⟨i,j,?_⟩
  simp only [changeCoords,Int.cast_add,Int.cast_one]
  unfold block at h
  ring_nf at h ⊢
  exact h

theorem strict_gap (a : ℝ) :
    1 / (2*a^2+2) < 1 / (2*a^2+1) := by
  apply one_div_lt_one_div_of_lt <;> nlinarith [sq_nonneg a]

/-- Scaling the plane by 1/(a+2) gives strength one and demand 4/(a+2). -/
theorem continuous_gap (a : ℝ) (ha : 2 ≤ a) :
    (a+2)^2 / (2*a^2+2) < 1 / (2*(1-(4/(a+2))/2)^2) := by
  have ap : 0 < a := by linarith
  have bp : 0 < a+2 := by linarith
  have bp' : a+2 ≠ 0 := bp.ne'
  have iden : 1-(4/(a+2))/2 = a/(a+2) := by field_simp; ring
  rw [iden]
  have step : 1 / (2*(a/(a+2))^2) = (a+2)^2/(2*a^2) := by
    field_simp
  rw [step]
  have e : 1 / (2*a^2+2) < 1 / (2*a^2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  simpa only [← mul_div_assoc, mul_one] using
    mul_lt_mul_of_pos_left e (show 0 < (a+2)^2 by positivity)

/-- A two-unit cap equals the indicator of a diamond plus the
indicator of the diamond one radius smaller. -/
theorem capacityTwo (a : ℝ) :
    (1 + 2*a*(a+1)) + (1 + 2*(a-1)*a) = 2*(2*a^2+1) := by ring

open Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 1600000

abbrev Site := ℤ × ℤ
def man (v p : Site) : ℤ := |v.1 - p.1| + |v.2 - p.2|
def strength (t : ℕ) (v p : Site) : ℤ := max ((t:ℤ) - man v p) 0
/-- At each site, a finite set of distinct towers suffices. Only sites
strictly closer than the strength can contribute a nonzero amount. -/
def Broadcast (T : Set Site) (t r : ℕ) : Prop :=
  ∀ v, ∃ S : Finset Site, (∀ p ∈ S, p ∈ T) ∧ (r:ℤ) ≤ ∑ p ∈ S, strength t v p

def box (n : ℕ) : Finset Site := (Icc (-(n:ℤ)) n) ×ˢ (Icc (-(n:ℤ)) n)
def live (T : Set Site) (n : ℕ) := (box n).filter (· ∈ T)

theorem box_card (n : ℕ) : (box n).card = (2*n+1)^2 := by
  have h : ((n:ℤ) + 1 + n).toNat = 2*n+1 := by omega
  simp [box, Int.card_Icc, h, pow_two]

theorem in_box (v : Site) (n : ℕ) :
    v ∈ box n ↔ (-(n:ℤ) ≤ v.1 ∧ v.1 ≤ n) ∧ (-(n:ℤ) ≤ v.2 ∧ v.2 ≤ n) := by
  simp [box]

def ring4 (p : Site) (m i : ℕ) : Finset Site :=
  {(p.1 + i, p.2 + m - i), (p.1 - (m:ℤ) + i, p.2 + i),
   (p.1 - i, p.2 - (m:ℤ) + i), (p.1 + m - i, p.2 - i)}

def diamond (p : Site) : ℕ → Finset Site
  | 0 => {p}
  | m+1 => diamond p m ∪ (range (m+1)).biUnion (ring4 p (m+1))

theorem diamond_covers (p v : Site) (m : ℕ) (h : man v p ≤ m) : v ∈ diamond p m := by
  unfold man at h
  simp only [abs_eq_max_neg] at h
  induction m with
  | zero =>
    simp only [diamond, mem_singleton, Prod.ext_iff]
    omega
  | succ m ih =>
    rw [diamond,mem_union]
    by_cases h1 : max (v.1-p.1) (-(v.1-p.1)) + max (v.2-p.2) (-(v.2-p.2)) ≤ (m:ℤ)
    · exact .inl (ih h1)
    right
    rw [mem_biUnion]
    by_cases ha : v.1 ≥ p.1 ∧ v.2 > p.2
    · refine ⟨(v.1-p.1).toNat, mem_range.mpr (by omega), ?_⟩
      simp only [ring4, mem_insert, mem_singleton, Prod.ext_iff]
      left; omega
    by_cases hb : v.1 < p.1 ∧ v.2 ≥ p.2
    · refine ⟨(v.2-p.2).toNat, mem_range.mpr (by omega), ?_⟩
      simp only [ring4, mem_insert, mem_singleton, Prod.ext_iff]
      right; left; omega
    by_cases hc : v.1 ≤ p.1 ∧ v.2 < p.2
    · refine ⟨(p.1-v.1).toNat, mem_range.mpr (by omega), ?_⟩
      simp only [ring4, mem_insert, mem_singleton, Prod.ext_iff]
      right; right; left; omega
    refine ⟨(p.2-v.2).toNat, mem_range.mpr (by omega), ?_⟩
    simp only [ring4, mem_insert, mem_singleton, Prod.ext_iff]
    right; right; right; omega

theorem diamond_card (p : Site) (m : ℕ) : (diamond p m).card ≤ 1 + 2*m*(m+1) := by
  induction m with
  | zero => simp [diamond]
  | succ m ih =>
    have four (i : ℕ) : (ring4 p (m+1) i).card ≤ 4 := by
      unfold ring4
      apply le_trans (card_insert_le _ _)
      apply Nat.add_le_add_right
      apply le_trans (card_insert_le _ _)
      apply Nat.add_le_add_right
      apply le_trans (card_insert_le _ _)
      simp
    rw [diamond]
    apply le_trans (card_union_le _ _)
    have hz := (card_biUnion_le (s := range (m+1)) (t := ring4 p (m+1))).trans
      (sum_le_card_nsmul _ _ 4 (fun i _ => four i))
    rw [card_range,smul_eq_mul] at hz
    exact (Nat.add_le_add ih hz).trans (le_of_eq (by ring))

def capped (a : ℕ) (v p : Site) : ℤ :=
  (if v ∈ diamond p a then 1 else 0) + (if v ∈ diamond p (a-1) then 1 else 0)

theorem cap_total (a n : ℕ) (ha : 2 ≤ a) (p : Site) :
    ∑ v ∈ box n, capped a v p ≤ 2*(2*(a:ℤ)^2+1) := by
  unfold capped
  rw [sum_add_distrib, sum_boole, sum_boole]
  have h (m : ℕ) : (((box n).filter (· ∈ diamond p m)).card : ℤ) ≤
      1 + 2*(m:ℤ)*(m+1) := by
    have h1 : (box n).filter (· ∈ diamond p m) ⊆ diamond p m :=
      fun u hu => (mem_filter.mp hu).2
    exact_mod_cast (card_le_card h1).trans (diamond_card p m)
  have z := add_le_add (h a) (h (a-1))
  rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at z
  exact z.trans (le_of_eq (by ring))

theorem receive_two {a n : ℕ} {T : Set Site} (ht : Broadcast T (a+1) 2)
    (v : Site) (hv : v ∈ box n) : 2 ≤ ∑ p ∈ live T (n+a), capped a v p := by
  obtain ⟨S,hS,hs⟩ := ht v
  have hn (p : Site) : 0 ≤ capped a v p := by unfold capped; split_ifs <;> omega
  by_cases h : ∃ p ∈ S, man v p < a
  · obtain ⟨p,hp,hd⟩ := h
    have hx : p ∈ live T (n+a) := by
      refine mem_filter.mpr ⟨(in_box _ _).mpr ?_, hS _ hp⟩
      rw [in_box] at hv
      simp only [man, abs_eq_max_neg] at hd
      omega
    have H := single_le_sum (f := capped a v) (fun i _ => hn i) hx
    have h1 := diamond_covers p v a (by omega)
    have h2 := diamond_covers p v (a-1) (by omega)
    exact le_trans (by simp [capped,h1,h2]) H
  · push Not at h
    let U := S.filter fun p => man v p ≤ a
    have sub : U ⊆ live T (n+a) := by
      intro p hp
      obtain ⟨hs',hd⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨(in_box _ _).mpr ?_,hS _ hs'⟩
      rw [in_box] at hv
      simp only [man, abs_eq_max_neg] at hd
      omega
    have eq : ∑ p ∈ U, strength (a+1) v p = ∑ p ∈ S, strength (a+1) v p := by
      apply sum_subset (filter_subset _ _)
      intro p hp hpu
      have hbig : ¬man v p ≤ a := fun h' => hpu (mem_filter.mpr ⟨hp,h'⟩)
      unfold strength
      omega
    norm_num at hs
    rw [← eq] at hs
    refine hs.trans ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hn i)))
    intro p hp
    obtain ⟨hs',hd⟩ := mem_filter.mp hp
    have hm := h p hs'
    unfold strength capped
    rw [if_pos (diamond_covers _ _ _ hd)]
    split <;> omega

theorem lower_count {a : ℕ} (ha : 2 ≤ a) {T : Set Site} (ht : Broadcast T (a+1) 2)
    (n : ℕ) : (2*n+1)^2 ≤ (live T (n+a)).card * (2*a^2+1) := by
  have h : ∑ _v ∈ box n, (2:ℤ) ≤ ∑ v ∈ box n, ∑ p ∈ live T (n+a), capped a v p :=
    sum_le_sum (fun v hv => receive_two ht v hv)
  rw [sum_const, box_card, nsmul_eq_mul, sum_comm] at h
  have h2 := h.trans (sum_le_card_nsmul _ _ _ (fun p _ => cap_total a n ha p))
  rw [nsmul_eq_mul] at h2
  have hh : (((2*n+1)^2:ℕ) : ℤ) ≤ ((live T (n+a)).card:ℤ) * (2*(a:ℤ)^2+1) := by
    linarith only [h2]
  exact_mod_cast hh



/-! The four real witnesses above are integer towers if the parameter is integral. -/

def node (a : ℕ) (i j : ℤ) : Site :=
  (((a:ℤ)+1)*i + (1-(a:ℤ))*j, ((a:ℤ)-1)*i + ((a:ℤ)+1)*j)

def pattern (a : ℕ) : Set Site := {p | ∃ i j : ℤ, p = node a i j}

theorem node_inj (a : ℕ) (i j k l : ℤ) (h : node a i j = node a k l) :
    i = k ∧ j = l := by
  apply injective (a:ℝ) i j k l
  · have hh := congrArg (fun p : Site => (p.1:ℝ)) h
    simp only [node] at hh
    push_cast at hh
    exact hh
  · unfold Y
    exact_mod_cast (congrArg Prod.snd h : ((a:ℤ)-1)*i+((a:ℤ)+1)*j =
      ((a:ℤ)-1)*k+((a:ℤ)+1)*l)

theorem signal_cast (a : ℕ) (v : Site) (i j : ℤ) :
    signal a v.1 v.2 i j = (strength (a+2) v (node a i j) : ℝ) := by
  unfold signal X Y strength man node
  simp only
  push_cast
  rfl

theorem pattern_broadcast {a : ℕ} (ha : 2 ≤ a) : Broadcast (pattern a) (a+2) 4 := by
  intro v
  obtain ⟨i,j,h⟩ := cover a v.1 v.2 (by exact_mod_cast ha)
  simp only [signal_cast] at h
  have hi : (4:ℤ) ≤ strength (a+2) v (node a i j) +
        strength (a+2) v (node a (i+1) j) + strength (a+2) v (node a i (j+1)) +
        strength (a+2) v (node a (i+1) (j+1)) := by exact_mod_cast h
  refine ⟨{node a i j, node a (i+1) j, node a i (j+1), node a (i+1) (j+1)}, ?_, ?_⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩
  · have ne (k l s t : ℤ) (hkl : k ≠ s ∨ l ≠ t) : node a k l ≠ node a s t :=
      fun eq => by have h' := node_inj a _ _ _ _ eq; omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ne _ _ _ _ (by omega), ne _ _ _ _ (by omega), ne _ _ _ _ (by omega)⟩),
        sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ne _ _ _ _ (by omega), ne _ _ _ _ (by omega)⟩),
        sum_insert (by simp only [mem_singleton]; exact ne _ _ _ _ (by omega)), sum_singleton]
    omega

/-! A disjoint packing argument avoids any area asymptotics for the lattice.
The offsets (k+b,k), with b=0,1 and 0 ≤ k < a²+1, represent distinct cosets. -/

def offsets (a : ℕ) := (range 2) ×ˢ (range (a^2+1))
def move (p : Site × (ℕ × ℕ)) : Site :=
  (p.1.1 + p.2.2 + p.2.1, p.1.2 + p.2.2)

theorem separate (a : ℕ) {p q : Site} (hp : p ∈ pattern a) (hq : q ∈ pattern a)
    {b k c l : ℕ} (hb : b < 2) (hc : c < 2) (hk : k < a^2+1) (hl : l < a^2+1)
    (h : move (p,b,k) = move (q,c,l)) : (p,b,k) = (q,c,l) := by
  obtain ⟨i,j,rfl⟩ := hp
  obtain ⟨u,v,rfl⟩ := hq
  simp only [move, Prod.ext_iff, node] at h
  have he : 2*(i-(a:ℤ)*j)+b = 2*(u-(a:ℤ)*v)+c := by linarith only [h.1,h.2]
  have hx : i-(a:ℤ)*j = u-(a:ℤ)*v := by omega
  have hd : ((a:ℤ)^2+1)*(j-v) = (l:ℤ)-k := by
    linarith only [h.2,congrArg (fun z => ((a:ℤ)-1)*z) hx]
  have hv : j = v := by
    have hk' : (k:ℤ) < (a:ℤ)^2+1 := by exact_mod_cast hk
    have hl' : (l:ℤ) < (a:ℤ)^2+1 := by exact_mod_cast hl
    rcases lt_trichotomy j v with hj|hj|hj
    · have hneg := mul_le_mul_of_nonneg_left (show j-v ≤ -1 by omega)
        (show 0 ≤ (a:ℤ)^2+1 by positivity)
      linarith
    · exact hj
    · have hpos := mul_le_mul_of_nonneg_left (show 1 ≤ j-v by omega)
        (show 0 ≤ (a:ℤ)^2+1 by positivity)
      linarith
  subst v
  rw [sub_self,mul_zero] at hd
  have hi : i = u := by omega
  have hbc : b = c := by omega
  have hkl : k = l := by omega
  rw [hi,hbc,hkl]

theorem upper_count (a n : ℕ) :
    (live (pattern a) n).card * (2*a^2+2) ≤ (2*(n+(a^2+1))+1)^2 := by
  have h : ((live (pattern a) n) ×ˢ offsets a).card ≤ (box (n+(a^2+1))).card := by
    apply card_le_card_of_injOn move
    · rintro ⟨p,b,k⟩ hp
      simp only [mem_coe, mem_product, live, mem_filter, in_box, offsets, mem_range] at hp
      simp only [mem_coe, in_box, move]
      omega
    · rintro ⟨p,b,k⟩ hp ⟨q,c,l⟩ hq heq
      simp only [mem_coe, mem_product, live, mem_filter, offsets, mem_range] at hp hq
      exact separate a hp.1.2 hq.1.2 hp.2.1 hq.2.1 hp.2.2 hq.2.2 heq
  rw [card_product,offsets,card_product,card_range,card_range,box_card] at h
  rw [show 2*a^2+2=2*(a^2+1) by ring]
  exact h

#print axioms lower_count
#print axioms pattern_broadcast
#print axioms upper_count



theorem offsets_cover (a : ℕ) (x y : ℤ) :
    ∃ p ∈ pattern a, ∃ b k : ℕ, b < 2 ∧ k < a^2+1 ∧ move (p,b,k) = (x,y) := by
  let w := (x-y)/2
  let b := (x-y)%2
  let D : ℤ := (a:ℤ)^2+1
  let m := y-((a:ℤ)-1)*w
  let k := m%D
  let j := m/D
  let i := w+(a:ℤ)*j
  have hD : 0 < D := by unfold D; positivity
  have hb : 0 ≤ b ∧ b < 2 := by unfold b; omega
  have hk : 0 ≤ k ∧ k < D := ⟨Int.emod_nonneg _ (ne_of_gt hD), Int.emod_lt_of_pos _ hD⟩
  have he : 2*w+b = x-y := by unfold w b; omega
  have hm : k + D*j = m := Int.emod_add_mul_ediv _ _
  refine ⟨node a i j, ⟨i,j,rfl⟩, b.toNat, k.toNat, by omega, ?_, ?_⟩
  · have h : (k.toNat:ℤ) < (a:ℤ)^2+1 := by rw [Int.toNat_of_nonneg hk.1]; exact hk.2
    exact_mod_cast h
  simp only [move,node,Prod.ext_iff,Int.toNat_of_nonneg hb.1, Int.toNat_of_nonneg hk.1]
  unfold i
  unfold D m at hm
  constructor <;> linarith only [he,hm]

theorem pattern_lower (a n : ℕ) :
    (2*n+1)^2 ≤ (live (pattern a) (n+(a^2+1))).card * (2*a^2+2) := by
  let F := live (pattern a) (n+(a^2+1)) ×ˢ offsets a
  have h : box n ⊆ F.image move := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨p,hp,b,k,hb,hk,he⟩ := offsets_cover a x y
    refine mem_image.mpr ⟨(p,b,k),?_,he⟩
    simp only [F,mem_product, live, mem_filter, in_box, offsets, mem_range]
    have hh := (in_box _ _).mp hxy
    simp only [move,Prod.ext_iff] at he
    exact ⟨⟨by omega,hp⟩,hb,hk⟩
  have hh := (card_le_card h).trans card_image_le
  rw [box_card] at hh
  unfold F offsets at hh
  rw [card_product,card_product,card_range,card_range] at hh
  rw [show 2*a^2+2=2*(a^2+1) by ring]
  exact hh

def ratio (T : Set Site) (n : ℕ) : ℝ := ((live T n).card : ℝ) / (2*(n:ℝ)+1)^2

theorem ratio_bounds (T : Set Site) (n : ℕ) : 0 ≤ ratio T n ∧ ratio T n ≤ 1 := by
  have h : (live T n).card ≤ (2*n+1)^2 := by rw [← box_card]; exact card_filter_le _ _
  unfold ratio
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

def edgeRatio (D : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  (2*(n:ℝ)+1+c)^2 / (D*(2*(n:ℝ)+1)^2)

theorem edge_limit {D : ℕ} (hD : 0 < D) (c : ℝ) :
    Tendsto (edgeRatio D c) atTop (𝓝 (1/(D:ℝ))) := by
  have h : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ 2*(n:ℝ)+1 by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
      tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => c/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have h1 : Tendsto (fun n : ℕ => (1+c/(2*(n:ℝ)+1))^2/(D:ℝ)) atTop (𝓝 (1/(D:ℝ))) := by
    have h2 := ((tendsto_const_nhds (x := (1:ℝ))).add h0).pow 2
    simpa using h2.div_const (D:ℝ)
  refine h1.congr ?_
  intro n
  unfold edgeRatio
  have hpos : (0:ℝ) < 2*(n:ℝ)+1 := by positivity
  field_simp

theorem below_edge {T : Set Site} {D K : ℕ} (hD : 0 < D)
    (hl : ∀ n, (2*n+1)^2 ≤ (live T (n+K)).card * D) :
    ∀ᶠ n : ℕ in atTop, edgeRatio D (-2*(K:ℝ)) n ≤ ratio T n := by
  refine (eventually_ge_atTop K).mono ?_
  intro n hn
  have e := hl (n-K)
  rw [Nat.sub_add_cancel hn] at e
  have h : (2*((n-K:ℕ):ℝ)+1)^2 ≤ ((live T n).card:ℝ)*D := by exact_mod_cast e
  rw [Nat.cast_sub hn] at h
  unfold edgeRatio ratio
  rw [← div_div, div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ (by positivity)]
  linarith only [h]

theorem above_edge (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ratio (pattern a) n ≤ edgeRatio (2*a^2+2) (2*((a^2+1:ℕ):ℝ)) n := by
  refine Eventually.of_forall ?_
  intro n
  have h : ((live (pattern a) n).card:ℝ)*((2*a^2+2:ℕ):ℝ) ≤
      (2*((n:ℝ)+((a^2+1:ℕ):ℝ))+1)^2 := by exact_mod_cast upper_count a n
  unfold edgeRatio ratio
  rw [← div_div, div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ (by positivity)]
  linarith only [h]

#print axioms pattern_lower



/-! Density is computed using the lattice square [-n,n]². For comparison
we treat both ordinary limits and the infimum of all lower densities. -/

theorem reaches_density (a : ℕ) :
    Tendsto (ratio (pattern a)) atTop (𝓝 (1/(2*(a:ℝ)^2+2))) := by
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (edge_limit (D := 2*a^2+2) (by omega) (-2*((a^2+1:ℕ):ℝ)))
    (edge_limit (D := 2*a^2+2) (by omega) (2*((a^2+1:ℕ):ℝ)))
    (below_edge (by omega) (pattern_lower a)) (above_edge a)
  push_cast at h
  exact h

theorem bBelow (T : Set Site) : IsBoundedUnder (· ≥ ·) atTop (ratio T) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (ratio_bounds T n).1)

theorem cbBelow (T : Set Site) : IsCoboundedUnder (· ≥ ·) atTop (ratio T) :=
  (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun n => (ratio_bounds T n).2)).isCoboundedUnder_ge

theorem two_liminf {a : ℕ} (ha : 2 ≤ a) {T : Set Site} (ht : Broadcast T (a+1) 2) :
    1 / (2*(a:ℝ)^2+1) ≤ liminf (ratio T) atTop := by
  have hl := below_edge (D := 2*a^2+1) (by omega) (lower_count ha ht)
  have hc := edge_limit (D := 2*a^2+1) (by omega) (-2*(a:ℝ))
  push_cast at hc
  apply (le_liminf_iff (cbBelow T) (bBelow T)).2
  intro b hb
  have hev := hc.eventually (lt_mem_nhds hb)
  exact (hev.and hl).mono fun n hh => lt_of_lt_of_le hh.1 hh.2

def densities (t r : ℕ) : Set ℝ :=
  {x | ∃ T : Set Site, Broadcast T t r ∧ Tendsto (ratio T) atTop (𝓝 x)}

def delta (t r : ℕ) : ℝ := sInf (densities t r)

def lowerValues (t r : ℕ) : Set ℝ :=
  {x | ∃ T : Set Site, Broadcast T t r ∧ liminf (ratio T) atTop = x}

def lowerDelta (t r : ℕ) : ℝ := sInf (lowerValues t r)

theorem full_grid {a : ℕ} (ha : 2 ≤ a) : (1:ℝ) ∈ densities (a+1) 2 := by
  refine ⟨Set.univ, ?_, ?_⟩
  · intro v
    refine ⟨{v}, fun _ _ => Set.mem_univ _, ?_⟩
    simp [strength, man]
    omega
  · have h : ratio Set.univ = fun _ => 1 := by
      funext n
      have he : live Set.univ n = box n := by ext; simp [live]
      unfold ratio
      rw [he,box_card]
      push_cast
      exact div_self (by positivity)
    rw [h]
    exact tendsto_const_nhds

theorem densities_sub (t r : ℕ) : densities t r ⊆ lowerValues t r := by
  rintro x ⟨T,ht,hx⟩
  exact ⟨T,ht,hx.liminf_eq⟩

theorem zero_lower (t r : ℕ) : BddBelow (lowerValues t r) := by
  refine ⟨0,?_⟩
  rintro x ⟨T,_,rfl⟩
  exact le_liminf_of_le (cbBelow T) (Eventually.of_forall fun n => (ratio_bounds T n).1)

theorem compare {a : ℕ} (ha : 2 ≤ a) :
    delta (a+2) 4 ≤ 1/(2*(a:ℝ)^2+2) ∧ 1/(2*(a:ℝ)^2+1) ≤ lowerDelta (a+1) 2 := by
  constructor
  · have hw : 1/(2*(a:ℝ)^2+2) ∈ densities (a+2) 4 :=
      ⟨pattern a, pattern_broadcast ha, reaches_density a⟩
    exact csInf_le ((zero_lower _ _).mono (densities_sub _ _)) hw
  · apply le_csInf (show (lowerValues (a+1) 2).Nonempty from ⟨1,densities_sub _ _ (full_grid ha)⟩)
    rintro x ⟨T,ht,rfl⟩
    exact two_liminf ha ht

/-- Even the infimum with a density limit at demand four is strictly below
the infimum allowing arbitrary lower densities at demand two. -/
theorem stronger_gap (s : ℕ) (hs : 3 ≤ s) : delta (s+1) 4 < lowerDelta s 2 := by
  have h := compare (a := s-1) (by omega)
  have hh := lt_of_le_of_lt h.1 (lt_of_lt_of_le (strict_gap ((s-1:ℕ):ℝ)) h.2)
  rwa [show s-1+2=s+1 by omega,show s-1+1=s by omega] at hh

theorem discrete_gap (s : ℕ) (hs : 3 ≤ s) : delta (s+1) 4 < delta s 2 := by
  have h : (densities s 2).Nonempty := by
    have h1 := full_grid (a := s-1) (by omega)
    rw [show s-1+1=s by omega] at h1
    exact ⟨1,h1⟩
  exact lt_of_lt_of_le (stronger_gap s hs)
    (csInf_le_csInf (zero_lower s 2) h (densities_sub _ _))

theorem lower_gap (s : ℕ) (hs : 3 ≤ s) : lowerDelta (s+1) 4 < lowerDelta s 2 := by
  have h : (densities (s+1) 4).Nonempty := by
    have hb := pattern_broadcast (a := s-1) (by omega)
    rw [show s-1+2=s+1 by omega] at hb
    exact ⟨_,_,hb,reaches_density _⟩
  exact lt_of_le_of_lt (csInf_le_csInf (zero_lower _ _) h (densities_sub _ _))
    (stronger_gap s hs)

/-- Negation of the stabilization assertion in Conjecture 8 of
Herrman and van Hintum, Discrete Applied Mathematics 289 (2021). -/
theorem refutation :
    ¬ (∀ r : ℕ, 2 ≤ r → ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → delta (s+1) (r+2) = delta s r) := by
  intro h
  obtain ⟨n,hn⟩ := h 2 le_rfl
  exact (discrete_gap (n+3) (by omega)).ne (hn (n+3) (by omega))

/-! The same statement with upper density (limsup) as the convention. -/
def upperValues (t r : ℕ) : Set ℝ :=
  {x | ∃ T : Set Site, Broadcast T t r ∧ limsup (ratio T) atTop = x}

def upperDelta (t r : ℕ) : ℝ := sInf (upperValues t r)

theorem bAbove (T : Set Site) : IsBoundedUnder (· ≤ ·) atTop (ratio T) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (ratio_bounds T n).2)

theorem limsup_between (t r : ℕ) (hne : (densities t r).Nonempty) :
    lowerDelta t r ≤ upperDelta t r ∧ upperDelta t r ≤ delta t r := by
  have sub : densities t r ⊆ upperValues t r := by
    rintro x ⟨T,ht,hx⟩
    exact ⟨T,ht,hx.limsup_eq⟩
  have bound : ∀ x ∈ upperValues t r, lowerDelta t r ≤ x := by
    rintro x ⟨T,ht,rfl⟩
    have hw : liminf (ratio T) atTop ∈ lowerValues t r := ⟨T,ht,rfl⟩
    exact (csInf_le (zero_lower t r) hw).trans (liminf_le_limsup (bAbove T) (bBelow T))
  exact ⟨le_csInf (hne.mono sub) bound,csInf_le_csInf ⟨_,bound⟩ hne sub⟩

theorem upper_gap (s : ℕ) (hs : 3 ≤ s) : upperDelta (s+1) 4 < upperDelta s 2 := by
  have h4 : (densities (s+1) 4).Nonempty := by
    have hb := pattern_broadcast (a := s-1) (by omega)
    rw [show s-1+2=s+1 by omega] at hb
    exact ⟨_,_,hb,reaches_density _⟩
  have h2 : (densities s 2).Nonempty := by
    have h1 := full_grid (a := s-1) (by omega)
    rw [show s-1+1=s by omega] at h1
    exact ⟨1,h1⟩
  exact lt_of_le_of_lt (limsup_between _ _ h4).2
    (lt_of_lt_of_le (stronger_gap s hs) (limsup_between _ _ h2).1)

theorem refutation_limsup :
    ¬ (∀ r : ℕ, 2 ≤ r → ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
        upperDelta (s+1) (r+2) = upperDelta s r) := by
  intro h
  obtain ⟨n,hn⟩ := h 2 le_rfl
  exact (upper_gap (n+3) (by omega)).ne (hn (n+3) (by omega))

#print axioms upper_gap
#print axioms refutation_limsup
#print axioms reaches_density
#print axioms two_liminf
#print axioms stronger_gap
#print axioms discrete_gap
#print axioms lower_gap
#print axioms refutation


#print axioms cover
#print axioms injective
#print axioms determinant
#print axioms strict_gap
#print axioms continuous_gap
#print axioms capacityTwo

end DemandFour
