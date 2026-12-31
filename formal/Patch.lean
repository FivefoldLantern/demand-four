import Quadratic
import Charge

/-! A global broadcast satisfies every local row. Missing towers consume
part of the full signal budget at the receiver. -/
namespace DemandFour.Poly
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

def mass (t : ℕ) : ℤ := ∑ i ∈ range t, (1+2*(i:ℤ)*(i+1))
lemma whole (t : ℕ) (w : Site) (S : Finset Site) : ∑ p ∈ S, strength t w p ≤ mass t := by
  have h (p : Site) :
      strength t w p ≤ ∑ i ∈ range t, if p ∈ diamond w i then (1:ℤ) else 0 := by
    let k := (man p w).toNat
    have hn : 0 ≤ man p w := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have he : man w p = man p w := by unfold man; rw [abs_sub_comm,abs_sub_comm w.2]
    have hs : (range t).filter (fun i => p ∈ diamond w i) = range t \ range k := by
      ext i
      simp only [mem_filter,mem_range,diamond_mem,mem_sdiff]
      unfold k
      omega
    rw [sum_boole,hs,card_sdiff]
    have hu : range k ∩ range t = range (min k t) := by ext i; simp
    simp only [hu,card_range,strength,he]
    unfold k
    omega
  apply le_trans (sum_le_sum fun i _ => h i)
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_boole]
  exact_mod_cast (card_le_card (show S.filter (· ∈ diamond w i) ⊆ diamond w i from
    fun _ h => (mem_filter.mp h).2)).trans (diamond_card w i)

structure Patch (p : Problem) (t : ℕ) where
  site : ℕ → Site
  receiver : ℕ → Site
  inj : ∀ i < p.n, ∀ j < p.n, site i = site j → i = j
  weight : ∀ j < p.k, ∀ i < p.n, p.r j i ≤ strength t (receiver j) (site i)
  need : ∀ j < p.k, (p.target j:ℤ) + mass t ≤ 4 + ∑ i ∈ range p.n, p.r j i

variable {T : Set Site} {p : Problem} {t : ℕ}

noncomputable def assignment (P : Patch p t) (T : Set Site) (v : Site) (i : ℕ) := ind T (v+P.site i)

lemma binary (P : Patch p t) (T : Set Site) (v : Site) :
    bits p.n (assignment P T v) := by
  intro i _
  unfold assignment ind
  split <;> omega

lemma satisfies (P : Patch p t) (ht : Broadcast T t 4) (v : Site) :
    p.sat (assignment P T v) := by
  intro j hj
  let w := v+P.receiver j
  obtain ⟨S,hS,hs⟩ := ht w
  let A := (range p.n).filter (fun i => v+P.site i ∉ T)
  let F := fun i => v+P.site i
  have hd : Disjoint S (A.image F) := by
    apply disjoint_left.mpr
    intro q hq hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hi).2 (hS _ hq)
  have h := whole t w (S ∪ A.image F)
  rw [sum_union hd,sum_image (by
    intro i hi k hk he
    exact P.inj _ (mem_range.mp (mem_filter.mp hi).1) _ (mem_range.mp (mem_filter.mp hk).1)
      (add_left_cancel he))] at h
  have he : ∑ i ∈ A, p.r j i ≤ ∑ i ∈ A, strength t w (F i) := by
    apply sum_le_sum
    intro i hi
    simpa [strength,man,w,F] using (P.weight j hj i (mem_range.mp (mem_filter.mp hi).1))
  have hq : ∑ i ∈ range p.n, p.r j i = dot p.n (assignment P T v) (p.r j) + ∑ i ∈ A, p.r j i := by
    unfold A dot
    rw [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold assignment ind
    split_ifs <;> simp_all only [one_mul,zero_mul,zero_add,add_zero]
  norm_num at hs
  linarith only [hs,h,he,hq,P.need j hj]
end DemandFour.Poly
