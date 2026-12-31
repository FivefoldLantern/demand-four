import PlaneDensity

namespace DemandFour.Plane
open Finset Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- The two integer shears in idx are bijections on lattice indices. -/
lemma idx_onto {A B : ℝ} (ha : 0 < A) (v : Site) :
    ∃ p ∈ lat A B, idx A B p = v := by
  obtain ⟨k,l⟩ := v
  let j := l - ⌊B*A/(A^2+B^2)*(k:ℝ)⌋
  let i := k - ⌊-(B*(j:ℝ)/A)⌋
  let p : Point := (A*i-B*j,B*i+A*j)
  have he : ⌊p.1/A⌋ = k := by
    change ⌊(A*(i:ℝ)-B*(j:ℝ))/A⌋ = k
    rw [sub_div,mul_div_cancel_left₀ _ ha.ne',sub_eq_add_neg,Int.floor_intCast_add]
    unfold i; omega
  refine ⟨p,⟨i,j,rfl,rfl⟩,?_⟩
  rw [idx,he,entry (p:=p) (i:=i) (j:=j) ha rfl rfl,Int.floor_intCast_add]
  simp [j]

lemma idx_core {A B n : ℝ} (ha : 0 < A) (hb : 0 ≤ B) {p : Point}
    (h : idx A B p ∈ rect (n*(1/A)-1) (n*(A/(A^2+B^2))-(B*A/(A^2+B^2)+1))) :
    inside n p := by
  set D := A^2+B^2
  have hd : 0 < D := by unfold D; positivity
  rw [rect,mem_product,idx] at h
  simp only [seg_mem,abs_le] at h
  have ex := Int.floor_le (p.1/A)
  have ex' := Int.lt_floor_add_one (p.1/A)
  have hx : |p.1| ≤ n := by
    rw [abs_le]
    have hl : -n/A ≤ p.1/A := by rw [neg_div,← mul_one n, mul_div_assoc]; linarith
    have hu : p.1/A ≤ n/A := by rw [← mul_one n,mul_div_assoc];linarith
    exact ⟨(div_le_div_iff_of_pos_right ha).mp hl,(div_le_div_iff_of_pos_right ha).mp hu⟩
  let c := B*A/D
  have hc : 0 ≤ c := by unfold c; positivity
  have he : (A*p.2-B*p.1)/D + c * ⌊p.1/A⌋ =
      p.2*(A/D) - c * (p.1/A - ⌊p.1/A⌋) := by unfold c; field_simp;ring
  have hu : 0 ≤ c * (p.1/A - ⌊p.1/A⌋) := mul_nonneg hc (sub_nonneg.mpr ex)
  have hl : c * (p.1/A - ⌊p.1/A⌋) ≤ c := mul_le_of_le_one_right hc (by linarith)
  have h1 := Int.floor_le ((A*p.2-B*p.1)/D + c * ⌊p.1/A⌋)
  have h2 := Int.lt_floor_add_one ((A*p.2-B*p.1)/D + c * ⌊p.1/A⌋)
  dsimp only [c,D] at h h1 h2 hu hl he hc ⊢
  refine ⟨hx,abs_le.mpr ⟨?_,?_⟩⟩
  · apply le_of_mul_le_mul_right _ (div_pos ha hd)
    rw [neg_mul];linarith
  · apply le_of_mul_le_mul_right _ (div_pos ha hd)
    linarith

lemma lattice_finite {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) :
    locallyFinite (lat A B) :=
  finite_of_bound (lat_bound ha hb (lt_add_one _))

def latticeCount {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (n : ℝ) :=
  ((lattice_finite ha hb n).toFinset.card : ℝ)

lemma lattice_upper {A B n : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hn : 0 ≤ n) :
    latticeCount ha hb n ≤ (2*(n*(1/A)+1)+1)*(2*(n*(A/(A^2+B^2))+(B*A/(A^2+B^2)+1))+1) := by
  have hd : 0 < A^2+B^2 := by positivity
  refine le_trans ?_ (rect_upper (by positivity) (by positivity))
  unfold latticeCount
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (idx A B)
  · intro p hp
    exact idx_mem ha hb ((lattice_finite ha hb n).mem_toFinset.mp hp).2
  · intro p hp q hq
    exact idx_inj ha ((lattice_finite ha hb n).mem_toFinset.mp hp).1
      ((lattice_finite ha hb n).mem_toFinset.mp hq).1

lemma lattice_lower {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) :
    ∀ᶠ n in atTop, (2*(n*(1/A)-1)-1)*(2*(n*(A/(A^2+B^2))-(B*A/(A^2+B^2)+1))-1)
      ≤ latticeCount ha hb n := by
  have hd : 0 < A^2+B^2 := by positivity
  filter_upwards [eventually_ge_atTop (2/(1/A)),
    eventually_ge_atTop ((B*A/(A^2+B^2)+2)/(A/(A^2+B^2)))] with n h1 h2
  have hu := (div_le_iff₀ (by positivity : 0 < 1/A)).mp h1
  have hv := (div_le_iff₀ (by positivity : 0 < A/(A^2+B^2))).mp h2
  refine (rect_lower (u:=n*(1/A)-1) (v:=n*(A/(A^2+B^2))-(B*A/(A^2+B^2)+1))
    (by linarith) (by linarith)).trans ?_
  unfold latticeCount
  apply Nat.cast_le.mpr
  refine le_trans ?_ (card_image_le (f:=idx A B))
  apply card_le_card
  intro v hv
  obtain ⟨p,hp,rfl⟩ := idx_onto (B:=B) ha v
  exact mem_image.mpr ⟨p,(lattice_finite ha hb n).mem_toFinset.mpr
    ⟨hp,idx_core ha hb hv⟩,rfl⟩

theorem lattice_density {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) :
    Tendsto (countRatio (lat A B) (lattice_finite ha hb)) atTop (𝓝 (1/(A^2+B^2))) := by
  have hd : 0 < A^2+B^2 := by positivity
  rw [show 1/(A^2+B^2) = 1/A * (A/(A^2+B^2)) by field_simp]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (area (1/A) (A/(A^2+B^2)) (-2) (-(B*A/(A^2+B^2)+2)))
    (area (1/A) (A/(A^2+B^2)) 1 (B*A/(A^2+B^2)+1)) ?_ ?_
  · filter_upwards [lattice_lower ha hb] with n hn
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact le_trans (le_of_eq (by ring)) hn
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with n hn
    exact div_le_div_of_nonneg_right (lattice_upper ha hb hn) (sq_nonneg _)

/-- A closed fundamental square based at p intersects the boundary of
the square of side 2n. Closed cells deliberately allow boundary ties. -/
def touches (A B n : ℝ) (p : Point) :=
  ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
    max |p.1 + A*u-B*v| |p.2 + B*u+A*v| = n

lemma touching_strip {A B n : ℝ} (ha : 0 < A) (hb : 0 ≤ B) {p : Point}
    (h : touches A B n p) :
    inside (n+(A+B+1)) p ∧ ¬ inside (n-(A+B+1)) p := by
  obtain ⟨u,v,hu,hu',hv,hv',he⟩ := h
  have huA := mul_le_of_le_one_right ha.le hu'
  have hvA := mul_le_of_le_one_right ha.le hv'
  have huB := mul_le_of_le_one_right hb hu'
  have hvB := mul_le_of_le_one_right hb hv'
  have h1 := mul_nonneg ha.le hu
  have h2 := mul_nonneg hb hv
  have h3 := mul_nonneg ha.le hv
  have h4 := mul_nonneg hb hu
  have hh := max_le_iff.mp he.le
  simp only [abs_le] at hh
  constructor
  · unfold inside
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith
  · intro hp
    simp only [inside,abs_le] at hp
    exact he.not_lt (max_lt (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))

/-- Linear boundary error, quantified over all finite families of cells. -/
theorem boundary_linear {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ S : Finset Point,
      (∀ p ∈ S, p ∈ lat A B ∧ touches A B n p) → (S.card:ℝ) ≤ C*(2*n) := by
  let d := A+B+1
  let x := 1/A
  let y := A/(A^2+B^2)
  let z := B*A/(A^2+B^2)+1
  have hd : 0 < d := by unfold d; positivity
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hz : 0 < z := by unfold z; positivity
  refine ⟨2*(x*(2*d*y+2*z+1)+y*(2*d*x+3)),by positivity,?_⟩
  have ht : Tendsto (fun n : ℝ => n-d) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+d)] with n hn
    linarith
  filter_upwards [ht.eventually (lattice_lower ha hb),eventually_ge_atTop (0:ℝ)] with n hn hn0
  intro S hS
  let F := (lattice_finite ha hb (n-d)).toFinset
  let G := (lattice_finite ha hb (n+d)).toFinset
  have hm : S ∪ F ⊆ G := by
    intro p hp
    apply (lattice_finite ha hb (n+d)).mem_toFinset.mpr
    rcases mem_union.mp hp with h|h
    · exact ⟨(hS p h).1,(touching_strip ha hb (hS p h).2).1⟩
    · obtain ⟨hp,h1,h2⟩ := (lattice_finite ha hb (n-d)).mem_toFinset.mp h
      exact ⟨hp,h1.trans (by linarith),h2.trans (by linarith)⟩
  have hdis : Disjoint S F := by
    apply disjoint_left.mpr
    intro p hs hf
    exact (touching_strip ha hb (hS p hs).2).2
      ((lattice_finite ha hb (n-d)).mem_toFinset.mp hf).2
  have hc := card_le_card hm
  rw [card_union_of_disjoint hdis] at hc
  have hh : (S.card:ℝ) + latticeCount ha hb (n-d) ≤ latticeCount ha hb (n+d) := by
    change (S.card:ℝ)+(F.card:ℝ) ≤ (G.card:ℝ)
    exact_mod_cast hc
  have hu := lattice_upper ha hb (show 0 ≤ n+d by positivity)
  have he : (2*((n+d)*x+1)+1)*(2*((n+d)*y+z)+1) -
      (2*((n-d)*x-1)-1)*(2*((n-d)*y-z)-1) =
      2*(x*(2*d*y+2*z+1)+y*(2*d*x+3))*(2*n) := by ring
  rw [← he]
  dsimp only [x,y,z]
  linarith only [hu,hn,hh]

#print axioms lattice_density
#print axioms boundary_linear
end
end DemandFour.Plane
