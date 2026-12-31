import GridFacts
namespace DemandFour.Cell
open Finset Filter Topology Tips
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

def square (b m : ℤ) := Ico b (b+m) ×ˢ Ico b (b+m)
def wrap (b m : ℤ) (p : Site) : Site := (b+(p.1-b)%m,b+(p.2-b)%m)

lemma wrapped {m : ℤ} (hm : 0 < m) (b : ℤ) (p : Site) : wrap b m p ∈ square b m := by
  simp only [square,wrap,mem_product,mem_Ico]
  have hx := Int.emod_nonneg (p.1-b) hm.ne'
  have hy := Int.emod_nonneg (p.2-b) hm.ne'
  have hx' := Int.emod_lt_of_pos (p.1-b) hm
  have hy' := Int.emod_lt_of_pos (p.2-b) hm
  omega

lemma fixed {b m : ℤ} {p : Site} (hp : p ∈ square b m) : wrap b m p = p := by
  simp only [square,mem_product,mem_Ico] at hp
  unfold wrap
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ p.1-b) (by omega : p.1-b < m),
    Int.emod_eq_of_lt (by omega : 0 ≤ p.2-b) (by omega : p.2-b < m)]
  simp

lemma wrap_plus (b m : ℤ) (p q : Site) : wrap b m (wrap b m p + q) = wrap b m (p+q) := by
  apply Prod.ext <;> simp only [wrap,Prod.fst_add,Prod.snd_add]
  · rw [show b+(p.1-b)%m+q.1-b = (p.1-b)%m+q.1 by ring, Int.emod_add_emod]
    congr 2;ring
  · rw [show b+(p.2-b)%m+q.2-b = (p.2-b)%m+q.2 by ring, Int.emod_add_emod]
    congr 2;ring

lemma unwrap {m : ℤ} {f : Site → ℤ} (hf : repeats m f) (b : ℤ) (p : Site) :
    f (wrap b m p) = f p := by
  have he : wrap b m p = p + ((-((p.1-b)/m))*m,(-((p.2-b)/m))*m) := by
    apply Prod.ext <;> simp only [wrap,Prod.fst_add,Prod.snd_add]
    · linarith [Int.emod_add_mul_ediv (p.1-b) m]
    · linarith [Int.emod_add_mul_ediv (p.2-b) m]
  rw [he]
  exact hf _ _ _

lemma translated {m : ℤ} {f : Site → ℤ} (hm : 0 < m) (hf : repeats m f)
    (b : ℤ) (q : Site) :
    (∑ p ∈ square b m, f (p+q)) = ∑ p ∈ square b m, f p := by
  apply sum_bij (fun p _ => wrap b m (p+q))
  · exact fun p _ => wrapped hm b _
  · intro p hp r hr he
    have h := congrArg (fun u => wrap b m (u + -q)) he
    simpa only [wrap_plus,add_neg_cancel_right,fixed hp,fixed hr] using h
  · intro p hp
    refine ⟨wrap b m (p + -q),wrapped hm _ _,?_⟩
    rw [wrap_plus,neg_add_cancel_right,fixed hp]
  · exact fun p _ => (unwrap hf b _).symm

theorem periodic_density {m : ℤ} {T : Set Site} (hm : 0 < m)
    (hf : repeats m (ind T)) (b : ℤ) :
    Tendsto (ratio T) atTop
      (𝓝 (((square b m).filter (· ∈ T)).card / ((square b m).card:ℝ))) := by
  have hc : (0:ℝ) < (square b m).card := by
    exact_mod_cast card_pos.mpr ⟨_,wrapped hm b 0⟩
  have he {d : ℝ} {W : Window} (h : Has W (ind T) d) :
      d = ((square b m).filter (· ∈ T)).card / ((square b m).card:ℝ) := by
    have hh := hasSum (s:=square b m) (F:=fun p v => ind T (v+p))
      (X:=fun _ => d) (fun p _ => h.translate p)
    have hk := hh.congr (g:=fun _ => ∑ p ∈ square b m, ind T p) (by
      intro v; simp_rw [add_comm v]; exact translated hm hf b v)
    have hu := tendsto_nhds_unique hk (hasConst W _)
    rw [eq_div_iff hc.ne',mul_comm]
    simpa only [sum_const,nsmul_eq_mul,ind,sum_boole,Int.cast_natCast] using hu
  obtain ⟨W,hW⟩ := lowerWindow T
  obtain ⟨u,hu,h⟩ := mapClusterPt_iff_ultrafilter.mp
    (MapClusterPt.limsup (bBelow T).isCoboundedUnder_le (bAbove T))
  have hs : Has ⟨u,hu⟩ (ind T) (limsup (ratio T) atTop) := by
    rw [Has,avgInd];exact h
  exact tendsto_of_liminf_eq_limsup (he hW) (he hs) (bAbove T) (bBelow T)

lemma box_eq (n : ℕ) : box n = square (-(n:ℤ)) (2*n+1) := by
  ext p
  simp only [box,square,mem_product,mem_Icc,mem_Ico]
  omega

def filled (T : Set Site) (t n : ℕ) :=
  {p | let q := wrap (-(n:ℤ)) (2*n+1) p
       q ∈ T ∨ q ∉ box (n-t)}

lemma filled_repeats (T : Set Site) (t n : ℕ) : repeats (2*n+1) (ind (filled T t n)) := by
  intro i j p
  let b : ℤ := -(n:ℤ)
  let m : ℤ := 2*n+1
  have he : wrap b m (p+(i*m,j*m)) = wrap b m p := by
    simp only [wrap,Prod.fst_add,Prod.snd_add,show p.1+i*m-b=p.1-b+i*m by ring,
      show p.2+j*m-b=p.2-b+j*m by ring,Int.add_mul_emod_self_right]
  have eqind {U : Set Site} {a b : Site} (h : a ∈ U ↔ b ∈ U) : ind U a = ind U b := by
    by_cases ha : a ∈ U
    · simp [ind,ha,h.mp ha]
    · simp [ind,ha,mt h.mpr ha]
  apply eqind
  dsimp only [b,m] at he
  simp only [filled,Set.mem_ofPred_eq,he]

theorem fill_covers {T : Set Site} {t : ℕ} (ht : 4 ≤ t) (hf : Broadcast T t 4) (n : ℕ) (hn : t ≤ n) :
    Broadcast (filled T t n) t 4 := by
  intro v
  let b : ℤ := -(n:ℤ)
  let m : ℤ := 2*n+1
  let q := wrap b m v
  by_cases hq : q ∈ box (n-t)
  ·   let S := (diamond q t).filter (· ∈ T)
      let f := fun p : Site => p+(v-q)
      refine ⟨S.image f,?_,?_⟩
      · intro u hu
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
        obtain ⟨hd,hp⟩ := mem_filter.mp hp
        have h := diamond_mem.mp hd
        unfold man at h
        have hu : p ∈ square b m := by
          change p ∈ square (-(n:ℤ)) (2*n+1)
          rw [← box_eq,in_box]
          rw [in_box] at hq
          simp only [abs_eq_max_neg] at *
          omega
        change wrap b m (p+(v-q)) ∈ T ∨ _
        left
        rw [show p+(v-q) = v+(p-q) by abel,← wrap_plus]
        change wrap b m (q+(p-q)) ∈ T
        rw [add_sub_cancel,fixed hu]
        exact hp
      · rw [sum_image (by intro p _ r _ h;exact add_right_cancel h)]
        have hv := (finite_range T t 4).mp hf q
        refine hv.trans (le_of_eq ?_)
        apply sum_congr rfl
        intro p _
        unfold strength man f
        simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
        rw [show v.1-(p.1+(v.1-q.1)) = q.1-p.1 by ring,
            show v.2-(p.2+(v.2-q.2)) = q.2-p.2 by ring]
  · refine ⟨{v},?_,?_⟩
    · intro p hp
      rw [mem_singleton] at hp
      subst p; exact Or.inr hq
    · simp [strength,man];omega


lemma filled_periodic (T : Set Site) (t n : ℕ) : twoPeriods (filled T t n) := by
  let S := filled T t n
  have h := filled_repeats T t n
  have h1 := h 1 0
  have h2 := h 0 1
  simp only [one_mul,zero_mul] at h1 h2
  refine ⟨2*n+1,by omega,fun x y => ?_⟩
  have hx := h1 (x,y)
  have hy := h2 (x,y)
  simp only [Prod.mk_add_mk,add_zero,ind] at hx hy
  split_ifs at hx hy <;> simp_all

theorem boundary_cost (T : Set Site) (t n : ℕ) (hn : t ≤ n) :
    (live (filled T t n) n).card ≤ (live T n).card + 4*t*(2*n+1) := by
  have hsub : box (n-t) ⊆ box n := by
    intro p hp
    rw [in_box] at hp ⊢;omega
  have hs : live (filled T t n) n ⊆ live T n ∪ (box n \ box (n-t)) := by
    intro p hp
    obtain ⟨hb,h⟩ := live_iff.mp hp
    have he := fixed (show p ∈ square (-(n:ℤ)) (2*n+1) by rw [← box_eq];exact hb)
    simp only [filled,Set.mem_ofPred_eq,he] at h
    rcases h with h|h
    · exact mem_union.mpr (.inl (live_iff.mpr ⟨hb,h⟩))
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hb,h⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [card_sdiff_of_subset hsub,box_card,box_card]
  apply Nat.add_le_add_left
  apply Nat.sub_le_iff_le_add.mpr
  have he : n = n-t+t := by omega
  nlinarith

theorem periodic_suffices {t : ℕ} (ht : 4 ≤ t) {d : ℝ}
    (hl : ∀ U, Broadcast U t 4 → twoPeriods U → d ≤ limsup (ratio U) atTop)
    {T : Set Site} (hf : Broadcast T t 4) : d ≤ liminf (ratio T) atTop := by
  obtain ⟨W,hw⟩ := lowerWindow T
  rw [Has,avgInd] at hw
  have hz : Tendsto (fun n : ℕ => 4*(t:ℝ)/(2*(n:ℝ)+1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_mono (fun n => show (n:ℝ) ≤ 2*(n:ℝ)+1 by
      linarith [Nat.cast_nonneg (α:=ℝ) n]) tendsto_natCast_atTop_atTop
  have hh := hw.add (hz.mono_left W.far)
  rw [add_zero] at hh
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hh (W.far ?_)
  filter_upwards [eventually_ge_atTop t] with n hn
  have h := hl _ (fill_covers ht hf n hn) (filled_periodic T t n)
  rw [(periodic_density (by omega : (0:ℤ)<2*n+1) (filled_repeats T t n) (-(n:ℤ))).limsup_eq,
    ← box_eq,box_card] at h
  have he : ratio (filled T t n) n ≤ ratio T n + 4*(t:ℝ)/(2*(n:ℝ)+1) := by
    unfold ratio
    have hc : ((live (filled T t n) n).card:ℝ) ≤
        ((live T n).card:ℝ) + 4*(t:ℝ)*(2*(n:ℝ)+1) := by exact_mod_cast boundary_cost T t n hn
    have hpos : 0 < 2*(n:ℝ)+1 := by positivity
    field_simp
    linarith
  push_cast at h
  exact h.trans he

#print axioms periodic_density
#print axioms boundary_cost
#print axioms fill_covers
#print axioms periodic_suffices
end
end DemandFour.Cell
