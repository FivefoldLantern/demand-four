import Quadratic
namespace DemandFour.Poly
open Finset
set_option maxHeartbeats 2000000

structure Node (p : Problem) (x f y : Vec) : Prop where
  binary : bits p.n x
  free : bits p.n f
  yes : bits p.n y
  disjoint : ∀ i < p.n, y i + f i ≤ 1
  below : ∀ i < p.n, y i ≤ x i
  above : ∀ i < p.n, x i ≤ y i + f i

variable {p : Problem} {x f y : Vec} {i : ℕ}

def loss (p : Problem) (f y : Vec) (i : ℕ) := f i * max (-(p.low f y i)) 0
def gap (p : Problem) (f y : Vec) : ℤ :=
  2*(p.q:ℤ) + (∑ i ∈ range p.n, loss p f y i) - p.score y

lemma Node.step (h : Node p x f y) (hi : i < p.n) (hf : f i = 1) :
    Node p x (dec f i) y ∨ Node p x (dec f i) (inc y i) := by
  have hy := h.disjoint i hi
  have hf' : bits p.n (dec f i) := by
    intro j hj
    unfold dec bump
    by_cases he : j=i
    · subst j; simp [hf]
    simpa [he] using h.free j hj
  rcases h.binary i hi with e|e
  · left
    refine ⟨h.binary,hf',h.yes,?_,h.below,?_⟩
    · intro j hj
      have := h.disjoint j hj
      unfold dec bump
      split <;> omega
    intro j hj
    have := h.above j hj
    have := h.yes j hj
    unfold dec bump
    split <;> subst_vars <;> omega
  right
  refine ⟨h.binary,hf',?_,?_,?_,?_⟩
  · intro j hj
    have := h.yes j hj
    unfold inc bump
    split <;> subst_vars <;> omega
  · intro j hj
    unfold dec inc
    linarith only [h.disjoint j hj]
  · intro j hj
    have := h.below j hj
    unfold inc bump
    split <;> subst_vars <;> omega
  intro j hj
  unfold dec inc
  linarith only [h.above j hj]

lemma relax (hp : Valid p) (h : Node p x f y) :
    (∑ i ∈ range p.n, (x i-y i) * p.low f y i) ≤ p.score x - p.score y := by
  rw [score_expand hp x y,add_sub_cancel_left,dot]
  apply sum_le_sum
  intro i hi
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (h.below _ (mem_range.mp hi)))
  apply add_le_add_right
  unfold dot
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  dsimp only
  have := h.free j hj
  have h1 := h.below j hj
  have h2 := h.above j hj
  rcases h.free j hj with e|e
  · rw [e,zero_mul,show x j-y j = 0 by omega,zero_mul]
  rw [e,one_mul]
  by_cases he : x j=y j
  · rw [he,sub_self,zero_mul]; omega
  rw [show x j-y j = 1 by omega,one_mul]
  omega

lemma loss_bound (hp : Valid p) (h : Node p x f y) :
    0 ≤ (∑ j ∈ range p.n, loss p f y j) ∧ (∑ j ∈ range p.n, loss p f y j) ≤ L := by
  have he (i) (hi : i < p.n) : 0 ≤ loss p f y i ∧ loss p f y i ≤ C := by
    have := abs_le.mp (hp.d h.free h.yes hi)
    unfold loss
    rcases h.free i hi with e|e <;> rw [e] <;> simp <;> omega
  refine ⟨sum_nonneg fun i hi => (he i (mem_range.mp hi)).1,?_⟩
  apply le_trans (le_abs_self _)
  refine (absSum hp.size (by decide : 0 ≤ C) ?_).trans (by decide)
  intro i hi
  rw [abs_of_nonneg (he i hi).1]
  exact (he i hi).2

lemma restrict (hp : Valid p) (h : Node p x f y) (bad : p.score x < 2*(p.q:ℤ)) :
    0 < gap p f y ∧ gap p f y < 3*L ∧
    ∀ i < p.n, x i ≤ y i + (if p.low f y i < gap p f y then f i else 0) := by
  let a := fun i => (x i-y i)*p.low f y i + loss p f y i
  have h0 (j) (hj : j ∈ range p.n) : 0 ≤ a j := by
    rw [mem_range] at hj
    have h1 := h.below j hj
    have h2 := h.above j hj
    unfold a loss
    rcases h.free j hj with e|e
    · rw [e,zero_mul,show x j-y j = 0 by omega,zero_mul]; omega
    rw [e,one_mul]
    by_cases he : x j=y j
    · rw [he,sub_self,zero_mul]; omega
    rw [show x j-y j = 1 by omega,one_mul]
    omega
  have hs : ∑ j ∈ range p.n, a j < gap p f y := by
    unfold a gap
    rw [sum_add_distrib]
    linarith only [relax hp h,bad]
  refine ⟨lt_of_le_of_lt (sum_nonneg h0) hs,?_,?_⟩
  · have hb := abs_le.mp (hp.bound h.yes)
    have hc := (loss_bound hp h).2
    have hd := hp.small
    have : 2*M < L := by decide
    unfold gap
    omega
  intro i hi
  split
  · exact h.above i hi
  have he := (single_le_sum h0 (mem_range.mpr hi)).trans_lt hs
  have h1 := h.below i hi
  have h2 := h.above i hi
  have h3 := h.free i hi
  by_contra hn
  unfold a loss at he
  rw [show x i-y i = 1 by omega,show f i=1 by omega,one_mul,one_mul] at he
  omega
end DemandFour.Poly
