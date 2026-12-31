import Profile
namespace DemandFour.Tips
open Finset
open scoped Classical
set_option maxHeartbeats 2400000

lemma hits_pack {f : ℕ → ℕ} (hf : ∀ i < 25, f i < 69) :
    hits (pack 25 f) = ∑ i ∈ range 25, if 4 < f i then 1 else 0 := by
  rw [hits,rep_eq]
  exact marks_sum le_rfl hf

lemma first_low {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 128) :
    first n (pack n f) = n ∨
      first n (pack n f) < n ∧ f (first n (pack n f)) < 4 := by
  induction n generalizing f with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pack,first]
    have h := hf 0 (by omega)
    set s := pack n (fun i => f (i+1))
    rw [show (f 0+128*s)%128 = f 0 by omega, show (f 0+128*s)/128 = s by omega]
    split
    · exact Or.inr ⟨by omega,by assumption⟩
    rcases ih (f:=fun i => f (i+1)) (fun i hi => hf _ (by omega)) with e|⟨e,k⟩
    · exact Or.inl (congrArg Nat.succ e)
    exact Or.inr ⟨Nat.succ_lt_succ e,k⟩

lemma unique_code {t : ℕ} {w u : Site} (hw : valid t w) (hu : valid t u)
    (he : code t w = code t u) (hk : K (code t w) < 7)
    (hn : repeatable (code t w) = false) : w = u := by
  obtain ⟨_,hx,hy,hk'⟩ := decode hw
  obtain ⟨_,hx',hy',hk''⟩ := decode hu
  rw [← he] at hx' hy' hk''
  simp only [repeatable, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hn
  simp only [U,V,clip] at hx hy hx' hy'
  simp only [abs_eq_max_neg] at hk' hk''
  rw [Prod.ext_iff]
  omega

def east (a : ℕ) : Site := (a,0)
def total (t : ℕ) (c : Site) (S : Finset Site) (i : ℕ) :=
  ∑ q ∈ S, give t (q-c) i

lemma total_le {T : Set Site} {S : Finset Site} (hs : ∀ p ∈ S, p ∈ T) (t : ℕ) (c : Site)
    (i : ℕ) : (total t c S i : ℤ) ≤ recv T t (c+pt i) := by
  unfold total give
  rw [Nat.cast_sum]
  simp only [Int.toNat_of_nonneg (cap_nn _ _),sub_sub]
  exact recv_sub hs

lemma total_bound {S : Finset Site} (hs : S.card ≤ 11) (t : ℕ) (c : Site)
    (i : ℕ) : total t c S i < 69 := by
  have h := sum_le_card_nsmul S (fun q => give t (q-c) i) 4 (fun _ _ => give_bound _ _ _)
  rw [smul_eq_mul] at h
  unfold total
  omega

lemma more {T : Set Site} {t i : ℕ} {c : Site} {S : Finset Site}
    (ht : Broadcast T t 4) (hl : total t c S i < 4) :
    ∃ q ∈ T, q ∉ S ∧ 0 < give t (q-c) i := by
  by_contra! h
  have hr := recv_four ht (c+pt i)
  have he : recv T t (c+pt i) ≤ (total t c S i : ℤ) := by
    let U := (diamond 0 t).filter fun p => c+pt i+p ∈ S
    have hsub : U.image (fun p => c+pt i+p) ⊆ S := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hp).2
    have eq : recv T t (c+pt i) = ∑ p ∈ U, cap t p * ind T (c+pt i+p) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro p hp hn
      by_cases hv : c+pt i+p ∈ T
      · have e := h _ hv (by intro e; exact hn (mem_filter.mpr ⟨hp,e⟩))
        rw [give,show c+pt i+p-c-pt i = p by abel] at e
        rw [show cap t p = 0 by have := cap_nn t p; omega,zero_mul]
      simp [ind,hv]
    rw [eq,total,Nat.cast_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    rw [sum_image (by intro a _ b _ h; exact add_left_cancel h)]
    apply sum_le_sum
    intro p _
    rw [give,show c+pt i+p-c-pt i = p by abel, Int.toNat_of_nonneg (cap_nn _ _)]
    exact mul_le_of_le_one_right (cap_nn _ _) (ind_le T _).2
  omega

lemma tip_dominates {T : Set Site} {t : ℕ} {p b : Site} {f : ℕ → ℕ}
    (hf : ∀ i < 25, f i < 69)
    (h : ∀ i < 25, (f i : ℤ) ≤ recv T t (p+b+pt i)) :
    (hits (pack 25 f) : ℤ) ≤ tipSum T t b p := by
  have hm : (range 25).image (fun i => -pt i) ⊆ diamond 0 3 := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [diamond_mem]
    simpa [man] using pt_bound i (mem_range.mp hi)
  rw [hits_pack hf, Nat.cast_sum, tipSum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => (ind_le _ _).1))
  rw [sum_image (by intro a ha b hb e; exact pt_inj (mem_range.mp ha) (mem_range.mp hb) (neg_inj.mp e))]
  apply sum_le_sum
  intro i hi
  rw [sub_neg_eq_add]
  split
  · have e : p+b+pt i ∈ hot T t := by
      change 0 < recv T t (p+b+pt i) - 4
      have := h i (mem_range.mp hi)
      omega
    simp [ind,e]
  simpa using (ind_le (hot T t) (p+b+pt i)).1

lemma candidate {a i : ℕ} (ha : 4 ≤ a) (hi : i < 25)
    {T : Set Site} {p q : Site} (hp : p ∈ T) (hq : q ∈ T) (hne : q ≠ p)
    (htip : tipSum T (a+2) (east a) p ≤ 4)
    (hg : 0 < give (a+2) (q-(p+east a)) i) :
    let w := q-(p+east a)
    (code (a+2) w,pack 25 (give (a+2) w)) ∈ candidates i ∧ K (code (a+2) w) < 7 := by
  let w := q-(p+east a)
  let z := code (a+2) w
  have hv : valid (a+2) w := give_valid hi hg
  have he : pack 25 (give (a+2) w) = pack 25 (profile z) := pack_congr fun _ hj => give_eq hv hj
  have ht : hits (initial + pack 25 (profile z)) ≤ 4 := by
    let S : Finset Site := {q,p}
    have hs : S.card ≤ 11 := by simp [S,hne]
    have hS : ∀ u ∈ S, u ∈ T := by simp [S,hq,hp]
    have H := (tip_dominates (p:=p) (b:=east a) (fun j _ => total_bound hs (a+2) (p+east a) j)
      (fun j _ => total_le hS (a+2) (p+east a) j)).trans htip
    have eq : pack 25 (total (a+2) (p+east a) S) = initial + pack 25 (profile z) := by
      rw [initial_eq,← he,← pack_add]
      apply pack_congr
      intro j hj
      rw [total,sum_insert (by simpa using hne),sum_singleton,show p-(p+east a) = (-(a:ℤ),0) by
        simp [east],give_anchor ha hj,add_comm]
    rw [eq] at H
    omega
  have h := List.all_eq_true.mp table z (List.mem_range.mpr (decode hv).1)
  have hA : allowed z = true := code_allowed (by omega) hv
  simp only [test,hA,Bool.not_true,decide_eq_false (not_lt.mpr ht),Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at h
  have H := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  have hn : profile z i ≠ 0 := by rw [← give_eq hv hi]; exact hg.ne'
  simp only [beq_eq_false_iff_ne.mpr hn,Bool.false_or,List.contains_iff_mem] at H
  change (z,pack 25 (give (a+2) w)) ∈ candidates i ∧ K z < 7
  rw [he]
  exact ⟨H,h.1⟩

end DemandFour.Tips
