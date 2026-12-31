import Capping
import Marginals
import TipCensus
import TipLemma
import Tiling
import OctagonBounds
import Residues
import Survey.Trace3Join002
import Survey.Trace4Join011
import Survey.Trace5Join001

/-! The paper's claims and the independent integer census.
Theorems 1.1 and 1.2 remain accessible through Theorems alone. -/
namespace DemandFour

theorem table_calls :
    Poly.Audit.checked Poly.T3.dataAudit Poly.T3.root 0 328944 ∧
    Poly.Audit.checked Poly.T4.dataAudit Poly.T4.root 0 852555 ∧
    Poly.Audit.checked Poly.T5.dataAudit Poly.T5.root 0 102866 :=
  ⟨Poly.T3.calls0,Poly.T4.calls0,Poly.T5.calls0⟩

#print axioms theorem_11
#print axioms theorem_12
#print axioms cover
#print axioms determinant
#print axioms offsets_cover
#print axioms separate
#print axioms reaches_density
#print axioms upper_gap
#print axioms refutation_limsup
#print axioms Plane.continuous_limsup
#print axioms Plane.scaled_cover
#print axioms Plane.tiles
#print axioms Plane.tile_partition
#print axioms Plane.tile_density
#print axioms Plane.finite_square
#print axioms Plane.scaled_formula
#print axioms Plane.boundary_linear
#print axioms Plane.lattice_density
#print axioms figure_one
#print axioms generators
#print axioms diamond_determinant
#print axioms diamond_exact
#print axioms exact_mass
#print axioms preserves_four
#print axioms preserves_two
#print axioms capped_two_exact
#print axioms capped_four_exact
#print axioms finite_range
#print axioms finite_additions
#print axioms comparison_five
#print axioms example_signals
#print axioms sample_exact
#print axioms Samples.sample_histograms
#print axioms exact_two
#print axioms attained3
#print axioms Poly.T3.integer_table
#print axioms Poly.T4.integer_table
#print axioms Poly.T5.integer_table
#print axioms Poly.T3.expansion
#print axioms Poly.T4.expansion
#print axioms Poly.T5.expansion
#print axioms Poly.T3.local_rows
#print axioms Poly.T4.local_rows
#print axioms Poly.T5.local_rows
#print axioms Poly.T3.minimum_bound
#print axioms Poly.T4.minimum_bound
#print axioms Poly.T5.minimum_bound
#print axioms Poly.T3.audit_data
#print axioms Poly.T4.audit_data
#print axioms Poly.T5.audit_data
#print axioms Poly.T3.calls0
#print axioms Poly.T4.calls0
#print axioms Poly.T5.calls0
#print axioms table_calls
#print axioms Poly.relax
#print axioms Poly.restrict
#print axioms Poly.satisfies
#print axioms Poly.certified
#print axioms Poly.sign_table
#print axioms Poly.nonnegative_marginals
#print axioms Poly.mono_extension
#print axioms Poly.forbid_large
#print axioms Poly.lexicographic_offsets
#print axioms Poly.all_strips
#print axioms Tips.tip_census
#print axioms Tips.eastern
#print axioms Tips.lemma_41
#print axioms Tips.exactly_four
#print axioms Tips.equality_geometry
#print axioms Tips.exact_large
#print axioms periodic_classification
#print axioms axes_of_independent
#print axioms Cell.fill_covers
#print axioms Cell.boundary_cost
#print axioms Cell.periodic_suffices
#print axioms Cell.periodic_density
#print axioms Cell.charge_chain
#print axioms Cell.charge_sum
#print axioms Cell.budget_sum
#print axioms Cell.multiple_period
#print axioms standard_eq
#print axioms standard_limit
#print axioms standard_period
#print axioms even_standard
#print axioms odd_fails
#print axioms checked_slopes
#print axioms five_fails
#print axioms proposition_51
#print axioms Oct.first_table
#print axioms Oct.second_table
#print axioms Oct.periodic
#print axioms Oct.ball_spec
#print axioms Oct.reaches_shift
#print axioms Oct.signal_eq
#print axioms Oct.density
#print axioms Oct.appendix_a
end DemandFour
