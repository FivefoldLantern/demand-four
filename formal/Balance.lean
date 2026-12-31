import Patch

/-! Verify simultaneous cancellation for all displacement classes.
The polynomial below is evaluated exactly at a base strictly larger than
the absolute sum in any coefficient, so the zero test loses no information. -/
namespace DemandFour.Poly
open Finset
set_option maxHeartbeats 2400000

lemma digits_zero {n : ℕ} {f : Vec} (hf : ∀ i < n, |f i| < B)
    (hz : ∑ i ∈ range n, f i * (B:ℤ)^i = 0) : ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => intro i hi; omega
  | succ n ih =>
    let z := ∑ i ∈ range n, f (i+1) * (B:ℤ)^i
    have he : z*(B:ℤ)+f 0=0 := by
      rw [sum_range_succ'] at hz
      unfold z
      simp only [sum_mul,pow_succ,← mul_assoc,pow_zero,mul_one] at hz ⊢
      exact hz
    have h0 := abs_lt.mp (hf 0 (by omega))
    have h1 : z = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have hc := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) (Int.natCast_nonneg B)
        linarith
      have hc := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (Int.natCast_nonneg B)
      linarith
    rw [h1,zero_mul,zero_add] at he
    intro i hi
    cases i with
    | zero => exact he
    | succ i => exact ih (f:=fun j => f (j+1)) (fun j hj => hf _ (by omega)) h1 i (by omega)

def tag (d : Site) := (d.1+12).toNat * 25 + (d.2+12).toNat
def untag (i : ℕ) : Site := ((i/25:ℕ)-12,(i%25:ℕ)-12)
def small (p : Site) : Prop := |p.1| ≤ 6 ∧ |p.2| ≤ 6

lemma tag_ok {p q : Site} (hp : small p) (hq : small q) :
    tag (p-q) < 625 ∧ untag (tag (p-q)) = p-q := by
  simp only [small,tag,untag,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at *
  omega

variable {p : Problem}
def coeff (p : Problem) (s : ℕ → Site) (k : ℕ) : ℤ :=
  ∑ i ∈ range p.n, ∑ j ∈ range p.n, if tag (s j-s i) = k then p.b i j else 0
def eval (p : Problem) (s : ℕ → Site) : ℤ :=
  ∑ i ∈ range p.n, ∑ j ∈ range p.n, p.b i j*(B:ℤ)^tag (s j-s i)

lemma coeff_bound (hp : Valid p) (s : ℕ → Site) (k : ℕ) : |coeff p s k| < B := by
  refine lt_of_le_of_lt (absSum hp.size (c:=85*M) (by decide) ?_) (by decide)
  intro i hi
  refine absSum hp.size (c:=M) (by decide) ?_
  intro j hj
  split
  · exact hp.quad i hi j hj
  decide

lemma regroup {s : ℕ → Site} (hs : ∀ i < p.n, small (s i)) (a : Vec) :
    ∑ k ∈ range 625, coeff p s k*a k =
    ∑ i ∈ range p.n, ∑ j ∈ range p.n, p.b i j * a (tag (s j-s i)) := by
  simp only [coeff,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have h := (tag_ok (hs j (mem_range.mp hj)) (hs i (mem_range.mp hi))).1
  simp [ite_mul,h]

lemma coeff_zero (hp : Valid p) {s : ℕ → Site} (hs : ∀ i < p.n, small (s i))
    (he : eval p s = 0) : ∀ k < 625, coeff p s k = 0 := by
  refine digits_zero (fun k _ => coeff_bound hp s k) ?_
  rw [regroup hs (fun i => (B:ℤ)^i)]
  exact he

lemma cancel (hp : Valid p) {s : ℕ → Site} (hs : ∀ i < p.n, small (s i))
    (he : eval p s = 0) (g : Site → ℝ) :
    ∑ i ∈ range p.n, ∑ j ∈ range p.n, (p.b i j:ℝ) * g (s j-s i) = 0 := by
  have hh : ∑ k ∈ range 625, (coeff p s k:ℝ) * g (untag k) = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [coeff_zero hp hs he k (mem_range.mp hk),Int.cast_zero,zero_mul]
  rw [← hh]
  simp only [coeff,Int.cast_sum,sum_mul]
  rw [sum_comm (s:=range 625)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s:=range 625)]
  apply sum_congr rfl
  intro j hj
  obtain ⟨h,e⟩ := tag_ok (hs j (mem_range.mp hj)) (hs i (mem_range.mp hi))
  simp [Int.cast_ite,ite_mul,h,e]
end DemandFour.Poly
