import Periods

/-! Finite cell sums, with no restriction on the size of a chosen period.
Large periods can be obtained by taking multiples. -/
namespace DemandFour.Cell
open Finset Tips
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma multiple_period {m : ℤ} {T : Set Site} (hr : repeats m (ind T)) (k : ℤ) :
    repeats (k*m) (ind T) := by
  intro x y
  simpa only [mul_assoc] using hr (x*k) (y*k)

variable {T : Set Site} {m : ℤ} {t a : ℕ}

lemma charge_sum (hm : 0 < m) (hr : repeats m (ind T)) (b : ℤ) (u : Site) :
    ∑ v ∈ square b m, loadAt T t u v = ∑ v ∈ square b m, charge T t u v := by
  simp only [loadAt,tipSum,charge,width,mul_sum]
  rw [sum_comm,sum_comm (s:=square b m)]
  apply sum_congr rfl
  intro p _
  let f := fun v => ind T v * ind (hot T t) (v+u-p)
  have hf : repeats m f := by
    intro x y v
    unfold f
    rw [hr x y v,show v+(x*m,y*m)+u-p = v+u-p+(x*m,y*m) by abel,
      hot_repeats hr x y (v+u-p)]
  refine (translated hm hf b (-u+p)).symm.trans ?_
  apply sum_congr rfl
  intro v _
  unfold f
  rw [mul_comm,show v+(-u+p)+u-p = v by abel,sub_eq_add_neg,add_assoc]

lemma budget_sum (hm : 0 < m) (hr : repeats m (ind T)) (b : ℤ) (u : Site) :
    ∑ v ∈ square b m, budget T t u v = ∑ v ∈ square b m, excess T t v := by
  have he : repeats m (excess T t) := by
    intro x y v
    unfold excess
    rw [recv_repeats hr x y v]
  simp only [budget,sub_eq_add_neg,sum_add_distrib,sum_neg_distrib,
    translated hm he b (-u),translated hm (hot_repeats (t:=t) hr) b (-u)]
  abel

lemma excess_sum (ha : 2 ≤ a) (hm : 0 < m) (hr : repeats m (ind T)) (b : ℤ) :
    ∑ v ∈ square b m, excess T (a+2) v =
      (8*(a:ℤ)^2+12)*((square b m).filter (· ∈ T)).card - 4*((square b m).card:ℤ) := by
  simp only [excess,recv,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum,translated hm hr b]
  rw [← sum_mul,capped_four_exact ha]
  simp only [ind,sum_boole]
  ring

theorem charge_chain (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4)
    (hm : 0 < m) (hr : repeats m (ind T)) (b : ℤ) :
    let N : ℤ := ((square b m).filter (· ∈ T)).card
    let M : ℤ := (square b m).card
    let Q := ∑ v ∈ square b m, charge T (a+2) (east a) v
    let E := ∑ v ∈ square b m, excess T (a+2) v
    4*N ≤ Q ∧ Q ≤ E ∧ E = (8*(a:ℤ)^2+12)*N-4*M ∧ M ≤ (2*(a:ℤ)^2+2)*N := by
  intro N M Q E
  have ht : tipLaw T (a+2) (east a) := fun _ hp => (eastern ha hf hp).1
  have he : E = (8*(a:ℤ)^2+12)*N-4*M := excess_sum (by omega : 2 ≤ a) hm hr b
  have h1 : 4*N ≤ Q := by
    unfold Q
    rw [← charge_sum hm hr]
    have hn : N = ∑ v ∈ square b m, ind T v := by simp [N,ind]
    rw [hn,mul_sum]
    exact sum_le_sum fun v _ => load_le ht v
  have h2 : Q ≤ E := by
    unfold E
    rw [← budget_sum hm hr b (east a)]
    exact sum_le_sum fun v _ => (charge_le (by omega) hf (east a) v).1
  exact ⟨h1,h2,he,by linarith only [h1,h2,he]⟩
#print axioms charge_chain
#print axioms multiple_period
end
end DemandFour.Cell
