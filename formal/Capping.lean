import GridFacts

namespace DemandFour
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

theorem preserves_four (T : Set Site) (t : ℕ) :
    Broadcast T t 4 ↔ ∀ v, 4 ≤ recv T t v := by
  refine ⟨fun h => recv_four h,fun h v => ?_⟩
  let s := (diamond 0 t).filter fun p => v+p ∈ T
  refine ⟨s.image (fun p => v+p),?_,?_⟩
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hu).2
  · rw [sum_image (by intro x _ y _ h; exact add_left_cancel h)]
    unfold s
    rw [sum_filter]
    refine (h v).trans (sum_le_sum ?_)
    intro p _
    rw [strength_shift]
    simp only [add_sub_cancel_left,ind]
    split <;> simp [cap]

theorem preserves_two {a : ℕ} (ha : 1 ≤ a) (T : Set Site) :
    Broadcast T (a+1) 2 ↔ ∀ v, ∃ S : Finset Site,
      (∀ p ∈ S, p ∈ T) ∧ 2 ≤ ∑ p ∈ S, capped a v p := by
  have he (v p : Site) : capped a v p = min (strength (a+1) v p) 2 := by
    simp only [capped,strength,diamond_mem]
    split_ifs <;> omega
  constructor
  · intro h v
    obtain ⟨S,hS,hs⟩ := h v
    refine ⟨S,hS,?_⟩
    by_cases hh : ∃ p ∈ S, 2 ≤ strength (a+1) v p
    · obtain ⟨p,hp,hp'⟩ := hh
      refine le_trans ?_ (single_le_sum (f:=fun q => capped a v q) (fun q _ => ?_) hp)
      · rw [he];omega
      · unfold capped;split_ifs <;> omega
    push Not at hh
    refine hs.trans (sum_le_sum ?_)
    intro p hp
    rw [he,min_eq_left (hh p hp).le]
  · intro h v
    obtain ⟨S,hS,hs⟩ := h v
    refine ⟨S,hS,hs.trans (sum_le_sum ?_)⟩
    intro p _
    rw [he]
    exact min_le_left _ _

theorem exact_mass (t : ℕ) (w : Site) :
    ∑ p ∈ diamond w t, strength t w p = Poly.mass t := by
  have hh (p : Site) :
      strength t w p = ∑ i ∈ range t, if p ∈ diamond w i then (1:ℤ) else 0 := by
    let k := (man p w).toNat
    have hn : 0 ≤ man p w := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have he : man w p = man p w := by unfold man; rw [abs_sub_comm,abs_sub_comm w.2]
    have hs : (range t).filter (fun i => p ∈ diamond w i) = range t \ range k := by
      ext i
      simp only [mem_filter,mem_range,diamond_mem,mem_sdiff]
      unfold k;omega
    rw [sum_boole,hs,card_sdiff]
    have hu : range k ∩ range t = range (min k t) := by ext i; simp
    simp only [hu,card_range,strength,he]
    unfold k;omega
  simp_rw [hh]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => diamond_sum (mem_range.mp hi).le w

#print axioms preserves_two
#print axioms preserves_four
#print axioms exact_mass
end DemandFour
