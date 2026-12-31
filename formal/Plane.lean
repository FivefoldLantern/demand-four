import Lattice

/-! Plane densities via rectangular counts. A rounded shear gives an injection
without a change-of-variables theorem. Samples at distance 2R certify the
opposite inequality for arbitrary locally finite sets. -/
noncomputable section
namespace DemandFour.Plane
open Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 1500000

abbrev Point := ℝ × ℝ
def inside (n : ℝ) (p : Point) := |p.1| ≤ n ∧ |p.2| ≤ n
def wt (t : ℝ) (v p : Point) := max (t - (|v.1-p.1| + |v.2-p.2|)) 0
def feasible (T : Set Point) (t r : ℝ) :=
  ∀ v, ∃ S : Finset Point, (∀ p ∈ S, p ∈ T) ∧ r ≤ ∑ p ∈ S, wt t v p

/-- A real eventual bound is imposed on every finite subcollection.
This also enforces local finiteness, since the boxes exhaust the plane.
Taking the infimum of eventual bounds is the limsup convention. -/
def bounds (T : Set Point) (d : ℝ) :=
  ∀ᶠ n : ℝ in atTop, ∀ S : Finset Point, (∀ p ∈ S, p ∈ T ∧ inside n p) →
    (S.card : ℝ) / (2*n)^2 ≤ d
def values (t r : ℝ) := {d : ℝ | ∃ T, feasible T t r ∧ bounds T d}
def density (t r : ℝ) : ℝ := sInf (values t r)

theorem bounded (t r : ℝ) : BddBelow (values t r) := by
  refine ⟨0, ?_⟩
  rintro d ⟨_,_,h⟩
  obtain ⟨n,hn⟩ := h.exists
  simpa using hn ∅ (by simp)

def seg (u : ℝ) := Icc (-⌊u⌋) ⌊u⌋
lemma seg_mem {u : ℝ} {k : ℤ} : k ∈ seg u ↔ |(k:ℝ)| ≤ u := by
  rw [seg, mem_Icc, abs_le, neg_le]
  simp only [Int.le_floor, Int.cast_neg, neg_le]

lemma seg_card {u : ℝ} (hu : 0 ≤ u) :
    ((seg u).card : ℝ) = 2*(⌊u⌋ : ℝ)+1 := by
  have hf := Int.floor_nonneg.mpr hu
  rw [seg, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

def rect (u v : ℝ) := seg u ×ˢ seg v

lemma rect_upper {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((rect u v).card : ℝ) ≤ (2*u+1)*(2*v+1) := by
  rw [rect, card_product, Nat.cast_mul, seg_card hu, seg_card hv]
  have : (0:ℝ) ≤ ⌊v⌋ := by exact_mod_cast Int.floor_nonneg.mpr hv
  exact mul_le_mul (by linarith [Int.floor_le u]) (by linarith [Int.floor_le v])
    (by linarith) (by linarith)

lemma rect_lower {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (2*u-1)*(2*v-1) ≤ ((rect u v).card : ℝ) := by
  rw [rect, card_product, Nat.cast_mul, seg_card (by linarith : 0 ≤ u),
      seg_card (by linarith : 0 ≤ v)]
  have : (0:ℝ) ≤ ⌊u⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ u)
  exact mul_le_mul (by linarith [Int.lt_floor_add_one u]) (by linarith [Int.lt_floor_add_one v])
    (by linarith) (by linarith)

lemma strip (x c : ℝ) :
    Tendsto (fun n : ℝ => (2*(n*x+c)+1)/(2*n)) atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℝ => (c+1/2)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have g := (tendsto_const_nhds (x := x)).add h
  rw [add_zero] at g
  refine g.congr' ((eventually_gt_atTop (0:ℝ)).mono ?_)
  intro n hn
  dsimp
  field_simp
  ring

lemma area (x y c d : ℝ) :
    Tendsto (fun n : ℝ => (2*(n*x+c)+1)*(2*(n*y+d)+1)/(2*n)^2) atTop (𝓝 (x*y)) := by
  refine ((strip x c).mul (strip y d)).congr ?_
  intro n
  rw [div_mul_div_comm, sq]

def lat (A B : ℝ) : Set Point :=
  {p | ∃ i j : ℤ, p.1 = A*i-B*j ∧ p.2 = B*i+A*j}

def idx (A B : ℝ) (p : Point) : Site :=
  (⌊p.1/A⌋, ⌊(A*p.2-B*p.1)/(A^2+B^2)+B*A/(A^2+B^2)*⌊p.1/A⌋⌋)

lemma entry {A B : ℝ} (ha : 0 < A) {p : Point} {i j : ℤ}
    (hx : p.1 = A*i-B*j) (hy : p.2 = B*i+A*j) :
    (A*p.2-B*p.1)/(A^2+B^2) = j := by
  have hd : 0 < A^2+B^2 := by positivity
  rw [hx, hy, div_eq_iff hd.ne']
  ring

lemma idx_inj {A B : ℝ} (ha : 0 < A) : Set.InjOn (idx A B) (lat A B) := by
  rintro p ⟨i,j,hx,hy⟩ q ⟨k,l,ux,uy⟩ e
  simp only [idx, Prod.mk.injEq, entry ha hx hy, entry ha ux uy] at e
  have h := e.1
  rw [e.1, Int.floor_intCast_add, Int.floor_intCast_add] at e
  have hj : j = l := by omega
  subst l
  rw [hx, ux, sub_div, sub_div, mul_div_cancel_left₀ _ ha.ne',
    mul_div_cancel_left₀ _ ha.ne', sub_eq_add_neg, sub_eq_add_neg,
    Int.floor_intCast_add, Int.floor_intCast_add] at h
  have hi : i = k := by omega
  exact Prod.ext (by rw [hx,ux,hi]) (by rw [hy,uy,hi])

lemma floor_bound {x y : ℝ} (h : |x| ≤ y) : |(⌊x⌋ : ℝ)| ≤ y+1 := by
  rw [abs_le] at *
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

lemma idx_mem {A B n : ℝ} (ha : 0 < A) (hb : 0 ≤ B) {p : Point} (h : inside n p) :
    idx A B p ∈ rect (n*(1/A)+1) (n*(A/(A^2+B^2))+(B*A/(A^2+B^2)+1)) := by
  set D := A^2+B^2
  have hd : 0 < D := by unfold D; positivity
  rw [rect, mem_product, idx]
  simp only [seg_mem]
  constructor
  · apply floor_bound
    rw [abs_div, abs_of_pos ha, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right h.1 ha.le
  rw [← add_assoc]
  apply floor_bound
  have he : (A*p.2-B*p.1)/D + B*A/D * ⌊p.1/A⌋ =
      p.2*(A/D) - B*A/D * (p.1/A - ⌊p.1/A⌋) := by field_simp; ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (div_pos ha hd), abs_mul, abs_of_nonneg (by positivity : 0 ≤ B*A/D),
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact add_le_add (mul_le_mul_of_nonneg_right h.2 (by positivity))
    (mul_le_of_le_one_right (by positivity) (by linarith [Int.lt_floor_add_one (p.1/A)]))

lemma lat_bound {A B d : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (h : 1/(A^2+B^2) < d) :
    bounds (lat A B) d := by
  have hd : 0 < A^2+B^2 := by positivity
  have hh := area (1/A) (A/(A^2+B^2)) 1 (B*A/(A^2+B^2)+1)
  rw [show 1/A * (A/(A^2+B^2)) = 1/(A^2+B^2) by field_simp] at hh
  refine ((hh.eventually (gt_mem_nhds h)).and (eventually_gt_atTop (0:ℝ))).mono ?_
  rintro n ⟨hn,hn'⟩ S hS
  apply le_trans _ (le_of_lt hn)
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans ?_ (rect_upper (by positivity) (by positivity))
  exact Nat.cast_le.mpr (card_le_card_of_injOn (idx A B) (fun p hp => idx_mem ha hb (hS p hp).2)
    (fun p hp q hq => idx_inj ha (hS p hp).1 (hS q hq).1))

lemma lat_upper {A B t r : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hf : feasible (lat A B) t r) :
    density t r ≤ 1/(A^2+B^2) := by
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => csInf_le (bounded _ _) ?_
  exact ⟨_,hf,lat_bound ha hb hd⟩

def sample (R : ℝ) (ij : Site) : Point :=
  (R*ij.1, 2*R*ij.2 + R*(↑(ij.1 % 2) : ℝ))

lemma sample_sep {R : ℝ} (hR : 0 < R) {u v : Site} (huv : u ≠ v) :
    2*R ≤ |(sample R u).1-(sample R v).1| + |(sample R u).2-(sample R v).2| := by
  have h : (2:ℤ) ≤ |u.1-v.1| + |(2*u.2+u.1%2)-(2*v.2+v.1%2)| := by
    rw [ne_eq, Prod.ext_iff] at huv
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> omega
  have e : (2:ℝ) ≤ |(u.1:ℝ)-v.1| + |(2*(u.2:ℝ)+↑(u.1%2))-(2*(v.2:ℝ)+↑(v.1%2))| := by
    exact_mod_cast h
  dsimp [sample]
  rw [← mul_sub, show 2*R*(u.2:ℝ)+R*↑(u.1%2)-(2*R*(v.2:ℝ)+R*↑(v.1%2)) =
    R*((2*(u.2:ℝ)+↑(u.1%2))-(2*(v.2:ℝ)+↑(v.1%2))) by ring,
    abs_mul, abs_mul, abs_of_pos hR, ← mul_add, mul_comm 2 R]
  exact mul_le_mul_of_nonneg_left e hR.le

lemma near {R r : ℝ} {T : Set Point} (hf : feasible T R r) (hr : 0 < r) (v : Point) :
    ∃ p ∈ T, |v.1-p.1|+|v.2-p.2| < R := by
  obtain ⟨S,hs,hw⟩ := hf v
  by_contra! he
  apply hr.not_ge
  apply hw.trans
  apply sum_nonpos
  intro p hp
  exact max_le (sub_nonpos.mpr (he p (hs p hp))) le_rfl

lemma sample_lower {R r d : ℝ} (hR : 0 < R) (hr : 0 < r) (hd : d ∈ values R r) :
    1/(2*R^2) ≤ d := by
  obtain ⟨T,hf,hb⟩ := hd
  choose f ht hp using fun i => near hf hr (sample R i)
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hij
    have hu := hp i
    rw [e] at hu
    linarith [sample_sep hR hij, hp j,
      abs_sub_le (sample R i).1 (f j).1 (sample R j).1,
      abs_sub_le (sample R i).2 (f j).2 (sample R j).2,
      abs_sub_comm (f j).1 (sample R j).1, abs_sub_comm (f j).2 (sample R j).2]
  have hh := area (1/R) (1/(2*R)) (-3) (-2)
  rw [show 1/R * (1/(2*R)) = 1/(2*R^2) by field_simp] at hh
  refine le_of_tendsto hh ((hb.and (eventually_ge_atTop (4*R))).mono ?_)
  rintro n ⟨hn,hn'⟩
  let S := rect (n*(1/R)+(-2)) (n*(1/(2*R))+(-1))
  apply le_trans _ (hn (S.image f) ?_)
  · rw [card_image_of_injective _ hinj]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hl : 1 ≤ n*(1/R)+(-2) := by field_simp; linarith
    have hk : 1 ≤ n*(1/(2*R))+(-1) := by field_simp; linarith
    apply le_trans _ (rect_lower hl hk)
    exact le_of_eq (by ring)
  intro p hp'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp'
  have hi' := mem_product.mp hi
  have hx := mul_le_mul_of_nonneg_left (seg_mem.mp hi'.1) hR.le
  have hy := mul_le_mul_of_nonneg_left (seg_mem.mp hi'.2) (show 0 ≤ 2*R by positivity)
  rw [show R*(n*(1/R)+ -2) = n-2*R by field_simp; ring] at hx
  rw [show 2*R*(n*(1/(2*R))+ -1) = n-2*R by field_simp; ring] at hy
  have hz : (|(↑(i.1%2):ℝ)|) ≤ 1 := by exact_mod_cast (show |i.1%2| ≤ 1 by rw [abs_le]; omega)
  have hc := hp i
  dsimp [sample] at hc
  have h1 := abs_add_le (R*(i.1:ℝ)) (- (R*(i.1:ℝ)-(f i).1))
  have h2 := abs_add_le (2*R*(i.2:ℝ)+R*↑(i.1%2)) (- (2*R*(i.2:ℝ)+R*↑(i.1%2)-(f i).2))
  rw [← sub_eq_add_neg, sub_sub_cancel, abs_neg, abs_mul, abs_of_pos hR] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, abs_neg] at h2
  have h3 := abs_add_le (2*R*(i.2:ℝ)) (R*↑(i.1%2))
  rw [abs_mul, abs_mul R, abs_of_pos hR, abs_of_pos (by positivity : 0 < 2*R)] at h3
  exact ⟨ht i, by linarith [abs_nonneg (2*R*(i.2:ℝ)+R*↑(i.1%2)-(f i).2)],
    by linarith [mul_le_mul_of_nonneg_left hz hR.le, abs_nonneg (R*(i.1:ℝ)-(f i).1)]⟩


lemma nearest (x u : ℝ) (hu : 0 < u) : ∃ i : ℤ, |x-2*u*i| ≤ u := by
  refine ⟨⌊(x+u)/(2*u)⌋, ?_⟩
  have h : 0 < 2*u := by positivity
  have l := (le_div_iff₀ h).mp (Int.floor_le ((x+u)/(2*u)))
  have k := (div_lt_iff₀ h).mp (Int.lt_floor_add_one ((x+u)/(2*u)))
  rw [abs_le]
  constructor <;> linarith

lemma tiles {R r : ℝ} (h : r < R) : feasible (lat (R-r) (R-r)) R r := by
  rintro ⟨x,y⟩
  set u := R-r
  obtain ⟨i,hi⟩ := nearest (x+y) u (sub_pos.mpr h)
  obtain ⟨j,hj⟩ := nearest (y-x) u (sub_pos.mpr h)
  refine ⟨{(u*i-u*j,u*i+u*j)}, ?_, ?_⟩
  · intro p hp
    obtain rfl := mem_singleton.mp hp
    exact ⟨i,j,rfl,rfl⟩
  rw [sum_singleton]
  apply le_max_of_le_left
  dsimp
  rw [abs_le] at hi hj
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

lemma squeeze {R r : ℝ} (hr : 0 < r) (h : r < R) :
    1/(2*R^2) ≤ density R r ∧ density R r ≤ 1/(2*(R-r)^2) := by
  have hu := sub_pos.mpr h
  constructor
  · have he : (values R r).Nonempty :=
      ⟨_,_,tiles h,lat_bound hu hu.le (lt_add_one _)⟩
    exact le_csInf he fun _ hd => sample_lower (hr.trans h) hr hd
  · simpa only [two_mul] using lat_upper hu hu.le (tiles h)

lemma right_limit {R : ℝ} (hR : 0 < R) :
    Tendsto (density R) (𝓝[>] 0) (𝓝 (1/(2*R^2))) := by
  have h : Tendsto (fun r : ℝ => 1/(2*(R-r)^2)) (𝓝[>] 0) (𝓝 (1/(2*R^2))) := by
    have hh : Tendsto (fun r : ℝ => R-r) (𝓝[>] 0) (𝓝 R) := by
      have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x:=R)).sub hid
    exact tendsto_const_nhds.div (tendsto_const_nhds.mul (hh.pow 2)) (by positivity)
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < R :=
    Eventually.and self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (hh.mono fun _ hr => (squeeze hr.1 hr.2).1) (hh.mono fun _ hr => (squeeze hr.1 hr.2).2)


def scaled (a : ℝ) (i j : ℤ) : Point := (X a i j/(a+2), Y a i j/(a+2))

lemma scaled_cover {a : ℝ} (ha : 2 ≤ a) :
    feasible (lat ((a+1)/(a+2)) ((a-1)/(a+2))) 1 (4/(a+2)) := by
  have hd : 0 < a+2 := by linarith
  rintro ⟨x,y⟩
  obtain ⟨i,j,h⟩ := cover a ((a+2)*x) ((a+2)*y) ha
  have hs (k l : ℤ) : wt 1 (x,y) (scaled a k l) =
      signal a ((a+2)*x) ((a+2)*y) k l/(a+2) := by
    dsimp [wt,scaled,signal]
    have hu (z w : ℝ) : |(a+2)*z-w|/(a+2) = |z-w/(a+2)| := by
      have hu' := abs_div ((a+2)*z-w) (a+2)
      rw [abs_of_pos hd, sub_div, mul_div_cancel_left₀ _ hd.ne'] at hu'
      exact hu'.symm
    rw [← max_div_div_right hd.le, zero_div, sub_div, div_self hd.ne', add_div, hu, hu]
  have hm (k l : ℤ) : scaled a k l ∈ lat ((a+1)/(a+2)) ((a-1)/(a+2)) := by
    refine ⟨k,l,?_,?_⟩ <;> dsimp [scaled,X,Y] <;> ring
  refine ⟨{scaled a i j, scaled a (i+1) j, scaled a i (j+1), scaled a (i+1) (j+1)}, ?_, ?_⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact hm _ _
  have ne (k l s t : ℤ) (hkl : k ≠ s ∨ l ≠ t) : scaled a k l ≠ scaled a s t := by
    intro eq
    simp only [scaled, Prod.mk.injEq, div_left_inj' hd.ne'] at eq
    have he := injective a _ _ _ _ eq.1 eq.2
    omega
  rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ne _ _ _ _ (by omega), ne _ _ _ _ (by omega), ne _ _ _ _ (by omega)⟩),
      sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ne _ _ _ _ (by omega), ne _ _ _ _ (by omega)⟩),
      sum_insert (by simp only [mem_singleton]; exact ne _ _ _ _ (by omega)), sum_singleton]
  simp only [hs, ← add_div, ← add_assoc]
  exact div_le_div_of_nonneg_right h hd.le

theorem continuous_counterexample {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) :
    density 1 γ < 1/(2*(1-γ/2)^2) ∧
    Tendsto (density (1-γ/2)) (𝓝[>] 0) (𝓝 (1/(2*(1-γ/2)^2))) := by
  refine ⟨?_, right_limit (by linarith)⟩
  let a := 4/γ-2
  have ha : 2 ≤ a := by unfold a; field_simp; linarith
  have hd : 0 < a+2 := by linarith
  have he : γ = 4/(a+2) := by unfold a; field_simp; ring
  rw [he]
  apply lt_of_le_of_lt _ (continuous_gap a ha)
  have hw := lat_upper (by apply div_pos _ hd; linarith)
    (by apply div_nonneg _ hd.le; linarith) (scaled_cover ha)
  apply hw.trans
  rw [div_pow, div_pow, ← add_div, div_div_eq_mul_div, one_mul]
  exact le_of_eq (by ring)

#print axioms continuous_counterexample
end DemandFour.Plane
