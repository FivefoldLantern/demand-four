import Standard
namespace DemandFour
open Filter Finset
open scoped Topology Classical
noncomputable section

def fullSignal (T : Set Site) (t : ℕ) (v : Site) :=
  ∑ p ∈ (diamond v t).filter (· ∈ T), strength t v p

lemma fullSignal_max {T : Set Site} (t : ℕ) (v : Site)
    (S : Finset Site) (hs : ∀ p ∈ S, p ∈ T) :
    ∑ p ∈ S, strength t v p ≤ fullSignal T t v := by
  let U := S.filter (fun p => 0 < strength t v p)
  have he : ∑ p ∈ U, strength t v p = ∑ p ∈ S, strength t v p := by
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hn
    have hle : strength t v p ≤ 0 := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hp,h⟩)
    exact le_antisymm hle (le_max_right _ _)
  rw [← he]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨diamond_mem.mpr ?_,hs p hp⟩
    unfold strength man at h
    unfold man
    rw [abs_sub_comm p.1,abs_sub_comm p.2]
    omega
  · exact fun _ _ _ => le_max_right _ _

theorem finite_range (T : Set Site) (t r : ℕ) :
    Broadcast T t r ↔ ∀ v, (r:ℤ) ≤ fullSignal T t v := by
  constructor
  · intro h v
    obtain ⟨S,hs,hv⟩ := h v
    exact hv.trans (fullSignal_max t v S hs)
  · exact fun h v => ⟨_,fun _ hp => (mem_filter.mp hp).2,h v⟩

/-- The vectors in the small examples are exact receptions, including
all positive contributors, in the specified residue order. -/
lemma fullSignal_bound {T : Set Site} (t : ℕ) (v : Site) (d k : ℤ) (R : List ℤ)
    (ht : t ≤ 5) (h : ∀ p ∈ T, (p.1+k*p.2)%d ∈ R) :
    fullSignal T t v ≤ sample t d k ((v.1+k*v.2)%d) R := by
  exact sample_upper ht d k R v _ (fun p hp => h p (mem_filter.mp hp).2)

theorem sample_exact {t : ℕ} (ht : t ≤ 5) (d k : ℤ) (R : List ℤ) (v : Site) :
    fullSignal {p | (p.1+k*p.2)%d ∈ R} t v = sample t d k ((v.1+k*v.2)%d) R := by
  apply le_antisymm
  · exact fullSignal_bound t v d k R ht (fun _ h => h)
  · let f : Site → Site := fun u => v+u
    let P : Site → Prop := fun p => (p.1+k*p.2)%d ∈ R
    let S := window9.toFinset.filter (fun u => P (f u))
    have hs := fullSignal_max (T:={p | P p}) t v (S.image f) (by
      intro p hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hu).2)
    refine le_trans ?_ hs
    have hw : window9.Nodup := List.Nodup.product (by decide) (by decide)
    unfold sample
    rw [← List.sum_toFinset _ hw,sum_image (by intro x _ y _ h; exact add_left_cancel h)]
    unfold S
    rw [sum_filter]
    apply le_of_eq
    apply sum_congr rfl
    intro u _
    have he : ((v.1+k*v.2)%d+u.1+k*u.2)%d = ((v.1+u.1)+k*(v.2+u.2))%d := by
      rw [add_assoc _ u.1,Int.emod_add_emod]
      congr 1; ring
    simp [weightAt,P,f,he,strength,man]

lemma live_iff {T : Set Site} {p : Site} {n : ℕ} :
    p ∈ live T n ↔ p ∈ box n ∧ p ∈ T := mem_filter

theorem finite_additions {T : Set Site} {t r : ℕ} (ht : Broadcast T t r) (F : Finset Site) :
    Broadcast (T ∪ (F:Set Site)) t r ∧
    limsup (ratio (T ∪ (F:Set Site))) atTop = limsup (ratio T) atTop := by
  constructor
  · intro v
    obtain ⟨S,hs,hv⟩ := ht v
    exact ⟨S,fun p hp => Or.inl (hs p hp),hv⟩
  · let U := T ∪ (F : Set Site)
    have hb (n : ℕ) : ratio T n ≤ ratio U n ∧
        ratio U n ≤ ratio T n + (F.card:ℝ)/(2*(n:ℝ)+1)^2 := by
      have h1 : live T n ⊆ live U n := by
        intro p hp
        obtain ⟨a,b⟩ := live_iff.mp hp
        exact live_iff.mpr ⟨a,Or.inl b⟩
      have h2 : live U n ⊆ live T n ∪ F := by
        intro p hp
        obtain ⟨a,b|b⟩ := live_iff.mp hp
        · exact mem_union.mpr (Or.inl (live_iff.mpr ⟨a,b⟩))
        · exact mem_union.mpr (Or.inr b)
      unfold ratio
      rw [← add_div]
      exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h1) (by positivity),
        div_le_div_of_nonneg_right (by exact_mod_cast ((card_le_card h2).trans (card_union_le _ _))) (by positivity)⟩
    have h0 : Tendsto (fun n : ℕ => (F.card:ℝ)/(2*(n:ℝ)+1)^2) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
      let y := (x+limsup (ratio T) atTop)/2
      have hy : limsup (ratio T) atTop < y := by unfold y;linarith
      have hxy : 0 < x-y := by unfold y;linarith
      refine limsup_le_of_le (bBelow U).isCoboundedUnder_le ?_
      filter_upwards [eventually_lt_of_limsup_lt hy (bAbove T),h0.eventually (gt_mem_nhds hxy)]
        with n hn he
      exact (hb n).2.trans (by linarith)
    · exact limsup_le_limsup (Eventually.of_forall fun n => (hb n).1)
        (bBelow T).isCoboundedUnder_le (bAbove U)
#print axioms finite_range
#print axioms sample_exact
#print axioms finite_additions
end
end DemandFour
