import PlaneCount
/-! A finite-square bound without invoking a measure library. Split an
R-spaced mesh into the two checkerboard colors. Within either color the
open R-diamonds around distinct mesh points do not overlap. -/
namespace DemandFour.Plane
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

def mesh (R m : ℝ) (v : ℕ × ℕ) : Point := (R*v.1-m/2,R*v.2-m/2)

lemma mesh_sep {R : ℝ} (hR : 0 < R) (m : ℝ) {v w : ℕ × ℕ} (hne : v ≠ w)
    (hc : (v.1+v.2)%2 = (w.1+w.2)%2) :
    2*R ≤ |(mesh R m v).1-(mesh R m w).1| + |(mesh R m v).2-(mesh R m w).2| := by
  have h : (2:ℤ) ≤ |(v.1:ℤ)-w.1| + |(v.2:ℤ)-w.2| := by
    rw [ne_eq,Prod.ext_iff] at hne
    simp only [abs_eq_max_neg]
    omega
  have hh : (2:ℝ) ≤ |(v.1:ℝ)-w.1| + |(v.2:ℝ)-w.2| := by exact_mod_cast h
  simp only [mesh,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hR,← mul_add]
  rw [mul_comm 2 R]
  exact mul_le_mul_of_nonneg_left hh hR.le

theorem finite_square {R r m : ℝ} {T : Set Point} (hR : 0 < R) (hr : 0 < r)
    (hm : 0 ≤ m) (hf : feasible T R r) (hl : locallyFinite T) :
    m^2/(2*R^2) ≤ ((hl (m/2+R)).toFinset.card:ℝ) := by
  let n := ⌊m/R⌋₊+1
  let S := range n ×ˢ range n
  let F := (hl (m/2+R)).toFinset
  have hi (i : ℕ) (hi : i ∈ range n) : |R*i-m/2| ≤ m/2 := by
    have hh : (i:ℝ) ≤ m/R := (show (i:ℝ) ≤ (⌊m/R⌋₊:ℝ) by
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)).trans (Nat.floor_le (by positivity))
    have hu := (le_div_iff₀ hR).mp hh
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  choose f ht hp using fun v => near hf hr (mesh R m v)
  have hmem (v) (hv : v ∈ S) : f v ∈ F := by
    have hh := hp v
    have h1 := hi _ (mem_product.mp hv).1
    have h2 := hi _ (mem_product.mp hv).2
    change |(mesh R m v).1| ≤ _ at h1
    change |(mesh R m v).2| ≤ _ at h2
    apply (hl _).mem_toFinset.mpr
    refine ⟨ht v,?_,?_⟩
    · have := abs_sub_le (f v).1 (mesh R m v).1 0
      rw [sub_zero,sub_zero,abs_sub_comm (f v).1] at this
      linarith [abs_nonneg ((mesh R m v).2-(f v).2)]
    · have := abs_sub_le (f v).2 (mesh R m v).2 0
      rw [sub_zero,sub_zero,abs_sub_comm (f v).2] at this
      linarith [abs_nonneg ((mesh R m v).1-(f v).1)]
  let black := fun v : ℕ × ℕ => (v.1+v.2)%2 = 0
  have hcard (U : Finset (ℕ × ℕ)) (hu : U ⊆ S) (hc : ∀ i ∈ U, ∀ j ∈ U, black i ↔ black j) :
      U.card ≤ F.card := by
    apply card_le_card_of_injOn f (fun v hv => hmem v (hu hv))
    intro i h1 j h2 he
    by_contra hij
    have hh := hc i h1 j h2
    unfold black at hh
    have hsep := mesh_sep hR m hij (by omega)
    have h := hp i
    rw [he] at h
    linarith [hp j,abs_sub_le (mesh R m i).1 (f j).1 (mesh R m j).1,
      abs_sub_le (mesh R m i).2 (f j).2 (mesh R m j).2,
      abs_sub_comm (f j).1 (mesh R m j).1,abs_sub_comm (f j).2 (mesh R m j).2]
  have h1 := hcard (S.filter black) (filter_subset _ _) (fun i hi j hj =>
    iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h2 := hcard (S.filter (fun v => ¬ black v)) (filter_subset _ _) (fun i hi j hj =>
    iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hh := Nat.add_le_add h1 h2
  rw [card_filter_add_card_filter_not] at hh
  have he : (n:ℝ)*n ≤ (F.card:ℝ)+F.card := by
    unfold S at hh
    rw [card_product,card_range] at hh
    exact_mod_cast hh
  have hrn : m/R ≤ (n:ℝ) := by simpa [n] using (Nat.lt_floor_add_one (m/R)).le
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ m/R) hrn
  change _ ≤ (F.card:ℝ)
  rw [show m^2/(2*R^2) = m/R*(m/R)/2 by field_simp]
  linarith

#print axioms finite_square
end
end DemandFour.Plane
