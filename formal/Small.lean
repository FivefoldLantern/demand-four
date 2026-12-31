import Lattice

/-! Small strengths and periodic constructions. -/
noncomputable section
namespace DemandFour
open Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 2000000

def twoPeriods (T : Set Site) : Prop :=
  ∃ m : ℤ, 0 < m ∧ ∀ x y : ℤ,
    ((x+m,y) ∈ T ↔ (x,y) ∈ T) ∧ ((x,y+m) ∈ T ↔ (x,y) ∈ T)

theorem strength_one (T : Set Site) : ¬ Broadcast T 1 4 := by
  intro ht
  obtain ⟨S,_,hs⟩ := ht (0,0)
  have h : ∑ p ∈ S, strength 1 (0,0) p ≤ ∑ p ∈ S, if p = (0,0) then (1:ℤ) else 0 := by
    apply sum_le_sum
    rintro ⟨x,y⟩ _
    simp only [strength,man,abs_eq_max_neg,Prod.mk.injEq]
    split_ifs <;> omega
  rw [sum_ite_eq'] at h
  split at h <;> omega

theorem mass_two {T : Set Site} (ht : Broadcast T 2 4) (n : ℕ) :
    2*(2*n+1)^2 ≤ (live T (n+1)).card * 3 := by
  have h : ∑ _v ∈ box n, (4:ℤ) ≤ ∑ v ∈ box n, ∑ p ∈ live T (n+1), capped 1 v p := by
    apply sum_le_sum
    intro v hv
    obtain ⟨S,hS,hs⟩ := ht v
    let U := S.filter fun p => man v p ≤ 1
    have sub : U ⊆ live T (n+1) := by
      intro p hp
      obtain ⟨hs',hd⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨(in_box _ _).mpr ?_,hS _ hs'⟩
      rw [in_box] at hv
      simp only [man, abs_eq_max_neg] at hd
      omega
    have eq : ∑ p ∈ U, strength 2 v p = ∑ p ∈ S, strength 2 v p := by
      apply sum_subset (filter_subset _ _)
      intro p hp hpu
      have hbig : ¬man v p ≤ 1 := fun h' => hpu (mem_filter.mpr ⟨hp,h'⟩)
      unfold strength
      omega
    norm_num at hs
    rw [← eq] at hs
    have hn (i : Site) : 0 ≤ capped 1 v i := by unfold capped; split_ifs <;> omega
    refine hs.trans ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hn i)))
    intro p hp
    have hd := (mem_filter.mp hp).2
    have h1 := diamond_covers p v 1 (by omega)
    have h0 : 0 ≤ man v p := add_nonneg (abs_nonneg _) (abs_nonneg _)
    unfold strength capped
    rw [if_pos h1]
    split
    · omega
    · rename_i hnot
      have hbig : ¬man v p ≤ ((1-1:ℕ):ℤ) := fun h' => hnot (diamond_covers _ _ _ h')
      omega
  have hc (p : Site) : ∑ v ∈ box n, capped 1 v p ≤ 6 := by
    unfold capped
    rw [sum_add_distrib, sum_boole, sum_boole]
    have h' (m : ℕ) : ((box n).filter (· ∈ diamond p m)).card ≤ 1+2*m*(m+1) :=
      (card_le_card (show (box n).filter (· ∈ diamond p m) ⊆ diamond p m from
        fun u hu => (mem_filter.mp hu).2)).trans (diamond_card p m)
    have ha := h' 1
    have hb := h' (1-1)
    omega
  rw [sum_const, box_card, nsmul_eq_mul, sum_comm] at h
  have h2 := h.trans (sum_le_card_nsmul _ _ _ (fun p _ => hc p))
  rw [nsmul_eq_mul] at h2
  omega

lemma weighted_lower {T : Set Site} {D K m : ℕ} (hD : 0 < D)
    (h : ∀ n, m*(2*n+1)^2 ≤ (live T (n+K)).card * D) :
    (m:ℝ)/D ≤ liminf (ratio T) atTop := by
  have hl : ∀ᶠ n in atTop, (m:ℝ)*edgeRatio D (-2*(K:ℝ)) n ≤ ratio T n := by
    refine (eventually_ge_atTop K).mono ?_
    intro n hn
    have e := h (n-K)
    rw [Nat.sub_add_cancel hn] at e
    have hh : (m:ℝ)*(2*((n-K:ℕ):ℝ)+1)^2 ≤ ((live T n).card:ℝ)*D := by exact_mod_cast e
    rw [Nat.cast_sub hn] at hh
    unfold edgeRatio ratio
    rw [← mul_div_assoc, ← div_div, div_le_div_iff_of_pos_right (by positivity),
      div_le_iff₀ (by positivity)]
    linarith only [hh]
  have hc := (tendsto_const_nhds (x:=(m:ℝ))).mul (edge_limit hD (-2*(K:ℝ)))
  rw [← mul_div_assoc, mul_one] at hc
  apply (le_liminf_iff (cbBelow T) (bBelow T)).2
  intro b hb
  exact ((hc.eventually (lt_mem_nhds hb)).and hl).mono fun _ hh => lt_of_lt_of_le hh.1 hh.2

def stripe (D k a : ℤ) : Set Site := {v | (v.1+k*v.2)%D = a}
lemma stripe_mem {v : Site} {D k a : ℤ} : v ∈ stripe D k a ↔ (v.1+k*v.2)%D = a := Iff.rfl
def slide (p : Site × ℕ) : Site := (p.1.1+p.2,p.1.2)

lemma stripe_limit {D : ℕ} (hD : 0 < D) {k a : ℤ} (ha : 0 ≤ a) (ha' : a < D) :
    Tendsto (ratio (stripe D k a)) atTop (𝓝 (1/(D:ℝ))) := by
  have pos : (0:ℤ) < D := by omega
  have hl (n : ℕ) : (2*n+1)^2 ≤ (live (stripe D k a) (n+D)).card * D := by
    let F := live (stripe D k a) (n+D) ×ˢ range D
    have h : box n ⊆ F.image slide := by
      rintro ⟨x,y⟩ hxy
      let b := (x+k*y-a)%D
      have hb : 0 ≤ b ∧ b < D := ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
      refine mem_image.mpr ⟨((x-b,y),b.toNat),?_, by simp [slide,Int.toNat_of_nonneg hb.1]⟩
      simp only [F, mem_product, live, mem_filter, in_box, stripe_mem, mem_range]
      have hh := (in_box _ _).mp hxy
      refine ⟨⟨by omega,?_⟩, by omega⟩
      have he : b + (D:ℤ)*((x+k*y-a)/D) = x+k*y-a := Int.emod_add_mul_ediv _ _
      rw [show x-b+k*y = a+D*((x+k*y-a)/D) by linarith,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha ha']
    have hh := (card_le_card h).trans card_image_le
    rw [box_card] at hh
    unfold F at hh
    rw [card_product,card_range] at hh
    exact hh
  have hu (n : ℕ) : (live (stripe D k a) n).card * D ≤ (2*(n+D)+1)^2 := by
    have h : ((live (stripe D k a) n) ×ˢ range D).card ≤ (box (n+D)).card := by
      apply card_le_card_of_injOn slide
      · rintro ⟨p,b⟩ hp
        simp only [mem_coe, mem_product, live, mem_filter, in_box, mem_range] at hp
        simp only [mem_coe, in_box, slide]
        omega
      · rintro ⟨⟨x,y⟩,b⟩ hp ⟨⟨u,v⟩,c⟩ hq heq
        simp only [mem_coe, mem_product, live, mem_filter, stripe_mem, mem_range] at hp hq
        simp only [slide, Prod.mk.injEq] at heq
        have he := congrArg (fun z : ℤ => (z+k*y-a)%D) heq.1
        have eq : y = v := heq.2
        subst v
        have e (w : ℤ) (j : ℕ) (h : (w+k*y)%D = a) (hj : j < D) :
            (w+j+k*y-a)%D = j := by
          have h' := Int.emod_add_mul_ediv (w+k*y) D
          rw [h] at h'
          rw [show w+j+k*y-a = (j:ℤ)+D*((w+k*y)/D) by linarith,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [e x b hp.1.2 hp.2, e u c hq.1.2 hq.2] at he
        have hbc : b = c := by exact_mod_cast he
        subst c
        have hxu : x = u := add_right_cancel heq.1
        subst u
        rfl
    rw [card_product,card_range,box_card] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (edge_limit hD (-2*(D:ℝ)))
    (edge_limit hD (2*(D:ℝ))) (below_edge hD hl) (Eventually.of_forall ?_)
  intro n
  have h : ((live (stripe D k a) n).card:ℝ)*D ≤ (2*((n:ℝ)+D)+1)^2 := by exact_mod_cast hu n
  unfold edgeRatio ratio
  rw [← div_div, div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ (by positivity)]
  linarith only [h]


def pairPattern (D k a b : ℤ) := stripe D k a ∪ stripe D k b

lemma pair_limit {D : ℕ} (hD : 0 < D) {k a b : ℤ}
    (ha : 0 ≤ a) (ha' : a < D) (hb : 0 ≤ b) (hb' : b < D) (hab : a ≠ b) :
    Tendsto (ratio (pairPattern D k a b)) atTop (𝓝 (2/(D:ℝ))) := by
  have h := (stripe_limit hD (k:=k) ha ha').add (stripe_limit hD (k:=k) hb hb')
  rw [← add_div, one_add_one_eq_two] at h
  refine h.congr ?_
  intro n
  have e : live (pairPattern D k a b) n = live (stripe D k a) n ∪ live (stripe D k b) n := by
    ext v
    simp [live, pairPattern, and_or_left]
  have hd : Disjoint (live (stripe D k a) n) (live (stripe D k b) n) := by
    apply disjoint_left.mpr
    intro p hp hq
    simp only [live, mem_filter, stripe_mem] at hp hq
    exact hab (hp.2.symm.trans hq.2)
  unfold ratio
  rw [e, card_union_of_disjoint hd, Nat.cast_add, add_div]

lemma pair_period {D k a b : ℤ} (hd : 0 < D) : twoPeriods (pairPattern D k a b) := by
  refine ⟨D,hd,fun x y => ?_⟩
  have e1 : x+D+k*y = (x+k*y)+D := by ring
  have e2 : x+k*(y+D) = (x+k*y)+D*k := by ring
  simp [pairPattern,stripe,e1,e2,Int.add_mul_emod_self_left]

lemma pattern_period (a : ℕ) : twoPeriods (pattern a) := by
  let A : ℤ := a
  let m : ℤ := 2*A^2+2
  refine ⟨m,by unfold m; positivity,fun x y => ?_⟩
  constructor <;> constructor
  · rintro ⟨i,j,h⟩
    refine ⟨i-(A+1),j+(A-1),?_⟩
    simp only [node, Prod.mk.injEq, m,A] at h ⊢
    constructor <;> linarith
  · rintro ⟨i,j,h⟩
    refine ⟨i+(A+1),j-(A-1),?_⟩
    simp only [node, Prod.mk.injEq, m,A] at h ⊢
    constructor <;> linarith
  · rintro ⟨i,j,h⟩
    refine ⟨i-(A-1),j-(A+1),?_⟩
    simp only [node, Prod.mk.injEq, m,A] at h ⊢
    constructor <;> linarith
  · rintro ⟨i,j,h⟩
    refine ⟨i+(A-1),j+(A+1),?_⟩
    simp only [node, Prod.mk.injEq, m,A] at h ⊢
    constructor <;> linarith

def attained (t : ℕ) (d : ℝ) :=
  ∃ T, twoPeriods T ∧ Broadcast T t 4 ∧ Tendsto (ratio T) atTop (𝓝 d)

theorem attained_large {a : ℕ} (ha : 2 ≤ a) :
    attained (a+2) (1/(2*(a:ℝ)^2+2)) :=
  ⟨pattern a,pattern_period a,pattern_broadcast ha,reaches_density a⟩

theorem upper_of_attained {t : ℕ} {d : ℝ} (h : attained t d) : upperDelta t 4 ≤ d := by
  obtain ⟨T,_,ht,hd⟩ := h
  have he : d ∈ densities t 4 := ⟨T,ht,hd⟩
  exact (limsup_between t 4 ⟨_,he⟩).2.trans (csInf_le ((zero_lower t 4).mono (densities_sub t 4)) he)

theorem exact_of_attained {t : ℕ} {d : ℝ} (h : attained t d)
    (hl : ∀ T, Broadcast T t 4 → d ≤ liminf (ratio T) atTop) : upperDelta t 4 = d := by
  refine le_antisymm (upper_of_attained h) ?_
  obtain ⟨T,_,ht,hd⟩ := h
  refine le_csInf (show (upperValues t 4).Nonempty from ⟨d,T,ht,hd.limsup_eq⟩) ?_
  rintro _ ⟨U,hU,rfl⟩
  exact (hl U hU).trans (liminf_le_limsup (bAbove U) (bBelow U))

theorem cover2 : Broadcast (pairPattern 3 1 1 2) 2 4 := by
  rintro ⟨x,y⟩
  have h : (x+1*y)%3 = 0 ∨ (x+1*y)%3 = 1 ∨ (x+1*y)%3 = 2 := by omega
  rcases h with h|h|h
  · refine ⟨{(x+(-1),y+(0)),(x+(0),y+(-1)),(x+(0),y+(1)),(x+(1),y+(0))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(0),y+(0)),(x+(0),y+(1)),(x+(1),y+(0))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(-1),y+(0)),(x+(0),y+(-1)),(x+(0),y+(0))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega

theorem attained2 : attained 2 (2/3) := by
  refine ⟨_,pair_period (by decide),cover2,?_⟩
  simpa using pair_limit (D:=3) (k:=1) (a:=1) (b:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem cover3 : Broadcast (pairPattern 9 2 0 5) 3 4 := by
  rintro ⟨x,y⟩
  have h : (x+2*y)%9 = 0 ∨ (x+2*y)%9 = 1 ∨ (x+2*y)%9 = 2 ∨ (x+2*y)%9 = 3 ∨ (x+2*y)%9 = 4 ∨ (x+2*y)%9 = 5 ∨ (x+2*y)%9 = 6 ∨ (x+2*y)%9 = 7 ∨ (x+2*y)%9 = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h
  · refine ⟨{(x+(0),y+(-2)),(x+(0),y+(0))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(-1),y+(0)),(x+(0),y+(2)),(x+(1),y+(-1))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(-2),y+(0)),(x+(0),y+(-1)),(x+(1),y+(1))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(-1),y+(-1)),(x+(0),y+(1)),(x+(2),y+(0))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(-1),y+(1)),(x+(0),y+(-2)),(x+(1),y+(0))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(0),y+(0)),(x+(0),y+(2))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(-1),y+(0)),(x+(1),y+(-1)),(x+(1),y+(1))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(-2),y+(0)),(x+(0),y+(-1)),(x+(0),y+(1)),(x+(2),y+(0))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega
  · refine ⟨{(x+(-1),y+(-1)),(x+(-1),y+(1)),(x+(1),y+(0))},?_,?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp only [pairPattern, Set.mem_union, stripe_mem] <;> omega
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega), sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp only [strength,man,abs_eq_max_neg]
    omega

theorem attained3 : attained 3 (2/9) := by
  refine ⟨_,pair_period (by decide),cover3,?_⟩
  simpa using pair_limit (D:=9) (k:=2) (a:=0) (b:=5) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem exact_two : upperDelta 2 4 = 2/3 ∧ attained 2 (2/3) ∧
    ∀ T, Broadcast T 2 4 → 2/3 ≤ liminf (ratio T) atTop := by
  have h (T) (ht : Broadcast T 2 4) : 2/3 ≤ liminf (ratio T) atTop := by
    simpa using weighted_lower (D:=3) (by decide) (mass_two ht)
  exact ⟨exact_of_attained attained2 h,attained2,h⟩

#print axioms strength_one
#print axioms exact_two
#print axioms attained3
#print axioms attained_large
end DemandFour
