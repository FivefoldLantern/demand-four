import Strip

namespace DemandFour.Poly
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

/-- The sign check for the two monotone inputs, independent of the
packed branch computation. -/
def signTest (p : Problem) :=
  all p.n (fun i => decide (0 ≤ p.c i + fast p.n (fun j => min (p.b i j) 0)))

theorem sign_table : signTest T3.problem = false ∧ signTest T4.problem = true ∧
    signTest T5.problem = true := by decide +kernel

theorem nonnegative_marginals {p : Problem} (h : signTest p = true)
    {x : Vec} (hx : bits p.n x) (i : ℕ) (hi : i < p.n) : 0 ≤ p.gain x i := by
  have h1 := of_decide_eq_true (all_iff.mp h i hi)
  rw [fast_eq] at h1
  refine h1.trans (add_le_add_right (sum_le_sum ?_) _)
  intro j hj
  rcases hx j (mem_range.mp hj) with he|he <;> simp [he]

theorem mono_extension {p : Problem} (h : signTest p = true)
    (hp : Valid p) {x y : Vec} (hx : bits p.n x) (hy : bits p.n y)
    (he : ∀ i < p.n, y i ≤ x i) : p.score y ≤ p.score x := by
  rw [score_expand hp x y]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro i hi
  refine mul_nonneg (sub_nonneg.mpr (he i (mem_range.mp hi))) ?_
  have hu := nonnegative_marginals h hx i (mem_range.mp hi)
  have hv := nonnegative_marginals h hy i (mem_range.mp hi)
  have ht : dot p.n (fun j => x j-y j) (p.b i) = p.gain x i - p.gain y i := by
    simp only [Problem.gain,dot,sub_mul,sum_sub_distrib]
    ring
  dsimp only
  rw [ht]
  linarith

theorem forbid_large {p : Problem} (h : signTest p = true) (hp : Valid p)
    {x y : Vec} (hx : bits p.n x) (hy : bits p.n y)
    (he : ∀ i < p.n, y i ≤ x i) {i : ℕ} (hi : i < p.n) (hz : y i = 0)
    (hbig : 2*(p.q:ℤ) ≤ p.score y + 2*p.gain y i)
    (hbad : p.score x < 2*(p.q:ℤ)) : x i = 0 := by
  rcases hx i hi with h0|h1
  · exact h0
  have hb : bits p.n (inc y i) := by
    intro j hj
    by_cases hh : j = i
    · subst j; simp [inc,bump,hz]
    · simpa [inc,bump,hh] using hy j hj
  have hh : ∀ j < p.n, inc y i j ≤ x j := by
    intro j hj
    by_cases hh : j = i
    · subst j; simp [inc,bump,hz,h1]
    · simpa [inc,bump,hh] using he j hj
  have hu := mono_extension h hp hx hb hh
  rw [score_inc hp hi] at hu
  exact (hbad.not_ge (hbig.trans hu)).elim

theorem lexicographic_offsets {p : Problem} (hp : Valid p) {s : ℕ → Site}
    (hs : ∀ i < p.n, small (s i)) (he : eval p s = 0) (d : Site) :
    ∑ i ∈ range p.n, ∑ j ∈ range p.n,
      (if Table.first (s i) (s j) && s j - s i == d then p.b i j else 0) = 0 := by
  let g := fun z : Site => if Table.first (0,0) z && z == d then (1:ℤ) else 0
  refine Eq.trans ?_ (cancel_int hp hs he g)
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hf : Table.first (s i) (s j) = Table.first (0,0) (s j - s i) := by
    simp only [Table.first,Prod.fst_sub,Prod.snd_sub]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    omega
  simp [hf,g]

#print axioms sign_table
#print axioms nonnegative_marginals
#print axioms mono_extension
#print axioms forbid_large
#print axioms lexicographic_offsets
end DemandFour.Poly
