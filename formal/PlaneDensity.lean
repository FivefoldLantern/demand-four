import Plane

/-! The eventual-bound formulation agrees with the infimum of upper
densities of locally finite sets. Unbounded upper densities correspond
to the empty set of real eventual bounds. -/
noncomputable section
namespace DemandFour.Plane
open Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 1500000

def locallyFinite (T : Set Point) :=
  ∀ n : ℝ, {p | p ∈ T ∧ inside n p}.Finite

def countRatio (T : Set Point) (h : locallyFinite T) (n : ℝ) :=
  ((h n).toFinset.card:ℝ)/(2*n)^2

lemma finite_of_bound {T : Set Point} {d : ℝ} (h : bounds T d) : locallyFinite T := by
  intro n
  by_contra h'
  have hi : {p | p ∈ T ∧ inside n p}.Infinite := h'
  obtain ⟨m,hm,h1,h2⟩ := (h.and ((eventually_ge_atTop n).and (eventually_gt_atTop (0:ℝ)))).exists
  obtain ⟨k,hk⟩ := exists_nat_gt (d*(2*m)^2)
  obtain ⟨S,hS,he⟩ := hi.exists_subset_card_eq k
  have hle := hm S (by
    intro p hp
    obtain ⟨e,hx,hy⟩ := hS hp
    exact ⟨e,hx.trans h1,hy.trans h1⟩)
  rw [he,div_le_iff₀ (by positivity)] at hle
  exact hk.not_ge hle

lemma bound_iff {T : Set Point} (h : locallyFinite T) (d : ℝ) :
    bounds T d ↔ ∀ᶠ n in atTop, countRatio T h n ≤ d := by
  constructor
  · intro hb
    refine hb.mono fun n hn => hn (h n).toFinset ?_
    intro p hp
    exact (h n).mem_toFinset.mp hp
  intro hb
  refine hb.mono ?_
  intro n hn S hS
  refine le_trans ?_ hn
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact Nat.cast_le.mpr (card_le_card fun p hp => (h n).mem_toFinset.mpr (hS p hp))

def upperDensities (t r : ℝ) : Set ℝ :=
  {d | ∃ T, feasible T t r ∧ ∃ h : locallyFinite T,
    (∃ C, ∀ᶠ n in atTop, countRatio T h n ≤ C) ∧ limsup (countRatio T h) atTop = d}
def upperDensity (t r : ℝ) := sInf (upperDensities t r)

theorem density_eq (t r : ℝ) : density t r = upperDensity t r := by
  have hz (T : Set Point) (h : locallyFinite T) : BddBelow {x | ∀ᶠ n in atTop, countRatio T h n ≤ x} := by
    refine ⟨0,?_⟩
    intro d hd
    obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, countRatio T h n ≤ d from hd).exists
    exact le_trans (by unfold countRatio; positivity) hn
  have hu : BddBelow (upperDensities t r) := by
    refine ⟨0,?_⟩
    rintro _ ⟨T,_,h,⟨C,hC⟩,rfl⟩
    rw [limsup_eq]
    apply le_csInf (show {x | ∀ᶠ n in atTop, countRatio T h n ≤ x}.Nonempty from ⟨C,hC⟩)
    intro d hd
    obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, countRatio T h n ≤ d from hd).exists
    exact le_trans (by unfold countRatio; positivity) hn
  by_cases hne : (upperDensities t r).Nonempty
  · have hv : (values t r).Nonempty := by
      obtain ⟨_,T,hf,h,⟨C,hC⟩,_⟩ := hne
      exact ⟨C,T,hf,(bound_iff h C).mpr hC⟩
    refine le_antisymm (le_csInf hne ?_) (le_csInf hv ?_)
    · rintro _ ⟨T,hf,h,⟨C,hC⟩,rfl⟩
      rw [limsup_eq]
      apply le_csInf (show {x | ∀ᶠ n in atTop, countRatio T h n ≤ x}.Nonempty from ⟨C,hC⟩)
      intro d hd
      exact csInf_le (bounded t r) ⟨T,hf,(bound_iff h d).mpr hd⟩
    rintro d ⟨T,hf,hb⟩
    have h := finite_of_bound hb
    have he := (bound_iff h d).mp hb
    have hw : limsup (countRatio T h) atTop ∈ upperDensities t r := ⟨T,hf,h,⟨d,he⟩,rfl⟩
    exact (csInf_le hu hw).trans (by rw [limsup_eq]; exact csInf_le (hz T h) he)
  have hv : ¬(values t r).Nonempty := by
    rintro ⟨d,T,hf,hb⟩
    have h := finite_of_bound hb
    exact hne ⟨_,T,hf,h,⟨d,(bound_iff h d).mp hb⟩,rfl⟩
  rw [density,upperDensity,Set.not_nonempty_iff_eq_empty.mp hv,Set.not_nonempty_iff_eq_empty.mp hne]

theorem continuous_limsup {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) :
    upperDensity 1 γ < 1/(2*(1-γ/2)^2) ∧
    Tendsto (upperDensity (1-γ/2)) (𝓝[>] 0) (𝓝 (1/(2*(1-γ/2)^2))) := by
  have e : density = upperDensity := funext fun t => funext (density_eq t)
  rw [← e]
  exact continuous_counterexample hγ h1

#print axioms density_eq
#print axioms continuous_limsup
end DemandFour.Plane
