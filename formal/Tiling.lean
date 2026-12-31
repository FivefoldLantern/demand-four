import PlaneSquare
import GridFacts

namespace DemandFour.Plane
open Filter Topology
noncomputable section
set_option maxHeartbeats 2000000

lemma projection_unique {x u : ℝ} (hu : 0 < u) {i j : ℤ}
    (hi : |x-2*u*i| < u) (hj : |x-2*u*j| < u) : i = j := by
  rw [abs_lt] at hi hj
  have h (s t : ℤ) (hst : s < t) : 2*u*s + 2*u ≤ 2*u*t := by
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show s+1 ≤ t by omega))
      (by positivity)
  rcases lt_trichotomy i j with h1|h1|h1
  · linarith [h _ _ h1]
  · exact h1
  · linarith [h _ _ h1]

def l1 (x p : Point) := |x.1-p.1|+|x.2-p.2|

theorem tile_partition {u : ℝ} (hu : 0 < u) :
    (∀ x : Point, ∃ p ∈ lat u u, l1 x p ≤ u) ∧
    (∀ x p q, p ∈ lat u u → q ∈ lat u u → l1 x p < u → l1 x q < u → p = q) := by
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨i,hi⟩ := nearest (x+y) u hu
    obtain ⟨j,hj⟩ := nearest (y-x) u hu
    refine ⟨(u*i-u*j,u*i+u*j),⟨i,j,rfl,rfl⟩,?_⟩
    rw [abs_le] at hi hj
    simp only [l1,abs_eq_max_neg,max_def]
    split_ifs <;> linarith
  · rintro x p q ⟨i,j,h1,h2⟩ ⟨k,l,h3,h4⟩ hp hq
    have proj (v : Point) (a b : ℤ) (hv : l1 x v < u)
        (ha : v.1 = u*a-u*b) (hb : v.2 = u*a+u*b) :
        |x.1+x.2-2*u*a| < u ∧ |x.2-x.1-2*u*b| < u := by
      unfold l1 at hv
      have hs := abs_add_le (x.1-v.1) (x.2-v.2)
      have hd := abs_sub (x.2-v.2) (x.1-v.1)
      rw [show x.1+x.2-2*u*a = x.1-v.1+(x.2-v.2) by rw [ha,hb];ring,
        show x.2-x.1-2*u*b = x.2-v.2-(x.1-v.1) by rw [ha,hb];ring]
      exact ⟨hs.trans_lt hv,hd.trans_lt (by rw [add_comm];exact hv)⟩
    obtain ⟨hi,hj⟩ := proj p i j hp h1 h2
    obtain ⟨hk,hl⟩ := proj q k l hq h3 h4
    have ei := projection_unique hu hi hk
    have ej := projection_unique hu hj hl
    exact Prod.ext (by rw [h1,h3,ei,ej]) (by rw [h2,h4,ei,ej])

theorem scaled_formula {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) :
    let a := 4/γ-2
    let R := 1-γ/2
    (a+2)^2/(2*a^2+2) = 1/(2*(R^2+γ^2/16)) ∧
    1/(2*(R^2+γ^2/16)) < 1/(2*R^2) := by
  intro a R
  have hr : 0 < R := by unfold R;linarith
  have he : a+2 = 4/γ := by unfold a;ring
  have hd : 0 < 2*(R^2+γ^2/16) := by positivity
  constructor
  · rw [he,div_eq_div_iff (by positivity) hd.ne']
    unfold a R
    field_simp;ring
  · exact one_div_lt_one_div_of_lt (by positivity)
      (by linarith [show 0 < γ^2 by positivity])

theorem tile_density {u : ℝ} (hu : 0 < u) :
    Tendsto (countRatio (lat u u) (lattice_finite hu hu.le)) atTop (𝓝 (1/(2*u^2))) := by
  simpa only [two_mul] using lattice_density hu hu.le

#print axioms tile_partition
#print axioms tile_density
#print axioms scaled_formula
end
end DemandFour.Plane
