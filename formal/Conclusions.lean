import Classification
import PlaneDensity

/-! The numerical input to the general argument consists of the three
small-strength lower bounds. Theorems.lean supplies their kernel proofs. -/
namespace DemandFour
open Filter Topology

def exactValue (t : ℕ) (d : ℝ) :=
  upperDelta t 4 = d ∧ attained t d ∧
  ∀ T, Broadcast T t 4 → d ≤ liminf (ratio T) atTop

lemma min_from_bound {t : ℕ} {d : ℝ} (ha : attained t d)
    (hl : ∀ T, Broadcast T t 4 → d ≤ liminf (ratio T) atTop) : exactValue t d :=
  ⟨exact_of_attained ha hl,ha,hl⟩

lemma all_large (h4 : ∀ T, Broadcast T 4 4 → 1/10 ≤ liminf (ratio T) atTop)
    (h5 : ∀ T, Broadcast T 5 4 → 1/20 ≤ liminf (ratio T) atTop) (t : ℕ) (ht : 4 ≤ t) :
    exactValue t (1/(2*((t:ℝ)-2)^2+2)) := by
  obtain ⟨a,rfl⟩ : ∃ a, t=a+2 := ⟨t-2,by omega⟩
  rw [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]
  by_cases h : 4 ≤ a
  · exact Tips.exact_large h
  apply min_from_bound (attained_large (by omega))
  rcases (show a=2 ∨ a=3 by omega) with rfl|rfl
  · norm_num
    exact h4
  norm_num
  exact h5

theorem classified (t : ℕ) (ht : 6 ≤ t) (T : Set Site) (hf : Broadcast T t 4)
    (hp : twoPeriods T) (hd : limsup (ratio T) atTop = upperDelta t 4) :
    ∃ p : Site, ∃ b : Bool, T = coset (t-2) p b := by
  have he : t-2+2 = t := by omega
  exact periodic_classification (a:=t-2) (by omega) (by rw [he]; exact hf) hp (by rw [he]; exact hd)

/-- Theorem 1.2, using upper densities on the grid and in the plane. -/
theorem theorem_12 :
    (∀ s : ℕ, 3 ≤ s → upperDelta (s+1) 4 < upperDelta s 2) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      Plane.upperDensity 1 γ < 1/(2*(1-γ/2)^2) ∧
      Tendsto (Plane.upperDensity (1-γ/2)) (𝓝[>] 0) (𝓝 (1/(2*(1-γ/2)^2))) :=
  ⟨upper_gap,fun _ h h' => Plane.continuous_limsup h h'⟩

#print axioms classified
#print axioms theorem_12
end DemandFour
