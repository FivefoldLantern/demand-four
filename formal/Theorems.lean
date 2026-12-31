import Conclusions
import Lower3
import Lower4
import Lower5

/-! Theorems 1.1 and 1.2 of Demand four on the square grid.
Theorem 1.2 is in Conclusions. Here the three small-strength certificates
complete the lower bounds in Theorem 1.1. -/
namespace DemandFour
open Filter

theorem theorem_11 :
    (∀ T : Set Site, ¬ Broadcast T 1 4) ∧
    exactValue 2 (2/3) ∧ exactValue 3 (2/9) ∧
    (∀ t : ℕ, 4 ≤ t → exactValue t (1/(2*((t:ℝ)-2)^2+2))) ∧
    ∀ t : ℕ, 6 ≤ t → ∀ T, Broadcast T t 4 → twoPeriods T →
      limsup (ratio T) atTop = upperDelta t 4 →
        ∃ p : Site, ∃ b : Bool, T = coset (t-2) p b :=
  ⟨strength_one,exact_two,
    min_from_bound attained3 (fun _ ht => Poly.T3.minimum_bound ht),
    all_large (fun _ ht => Poly.T4.minimum_bound ht) (fun _ ht => Poly.T5.minimum_bound ht),
    classified⟩

#print axioms theorem_11
#print axioms theorem_12
end DemandFour
