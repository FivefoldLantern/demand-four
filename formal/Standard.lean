import Theorems
namespace DemandFour
open Filter Finset
open scoped Topology
def standard (d : ℕ) (e : ℤ) : Set Site :=
  {p | ∃ x y : ℤ, p = ((d:ℤ)*x+e*y,y)}

lemma standard_eq (d : ℕ) (e : ℤ) : standard d e = stripe d (-e) 0 := by
  ext ⟨u,v⟩
  rw [stripe_mem]
  change (∃ x y : ℤ, (u,v) = ((d:ℤ)*x+e*y,y)) ↔ (u + -e*v) % (d:ℤ) = 0
  rw [← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨x,by ring⟩
  · rintro ⟨x,h⟩
    exact ⟨x,v,Prod.ext (by dsimp; linarith) rfl⟩

lemma standard_limit {d : ℕ} (hd : 0 < d) (e : ℤ) :
    Tendsto (ratio (standard d e)) atTop (𝓝 (1/(d:ℝ))) := by
  rw [standard_eq]
  exact stripe_limit hd le_rfl (by omega)

lemma standard_period {d : ℕ} (hd : 0 < d) (e : ℤ) : twoPeriods (standard d e) := by
  rw [standard_eq]
  have h := pair_period (D := d) (k := -e) (a := 0) (b := 0) (by omega)
  simpa [pairPattern] using h

lemma even_standard (n : ℕ) :
    pattern (2*n) = standard (2*(2*n)^2+2) (-(4*(n:ℤ)^2+2*n+1)) := by
  ext p
  constructor
  · rintro ⟨i,j,rfl⟩
    refine ⟨n*i+(n+1:ℤ)*j,(node (2*n) i j).2,Prod.ext ?_ rfl⟩
    simp only [node]; push_cast; ring
  · rintro ⟨x,y,rfl⟩
    refine ⟨(2*(n:ℤ)+1)*x-(n+1:ℤ)*y,(1-2*(n:ℤ))*x+n*y,?_⟩
    apply Prod.ext <;> simp only [node] <;> push_cast <;> ring

/-- A fixed window containing every possible contributor at strengths up to five. -/
def axis9 : List ℤ := [-4,-3,-2,-1,0,1,2,3,4]
def window9 := axis9.product axis9
def weightAt (t : ℕ) (d k h : ℤ) (R : List ℤ) (p : Site) : ℤ :=
  if (h+p.1+k*p.2)%d ∈ R then strength t (0,0) p else 0
def sample (t : ℕ) (d k h : ℤ) (R : List ℤ) :=
  (window9.map (weightAt t d k h R)).sum
def samples (t d : ℕ) (k : ℤ) (R : List ℤ) :=
  (List.range d).map fun h => sample t d k h R

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem example_signals :
    samples 2 3 1 [1,2] = [4,4,4] ∧
    samples 3 9 2 [0,5] = [4,4,4,4,4,4,4,6,4] := by decide +kernel

def badClass : List ℤ := [5,5,9,7,10,7,10,3,6,5,5,5,6,3,10,7,10,7,9,5]
theorem checked_slopes : (List.range 20).all
    (fun k => decide (sample 5 20 k (badClass[k]?.getD 0) [0] < 4)) = true := by
  decide +kernel

lemma axis_mem (x : ℤ) (hx : |x| ≤ 4) : x ∈ axis9 := by
  simp only [axis9,List.mem_cons,List.not_mem_nil,or_false]
  have := abs_le.mp hx
  omega

lemma sample_upper {t : ℕ} (ht : t ≤ 5) (d k : ℤ) (R : List ℤ)
    (v : Site) (S : Finset Site) (hs : ∀ p ∈ S, (p.1+k*p.2)%d ∈ R) :
    ∑ p ∈ S, strength t v p ≤ sample t d k ((v.1+k*v.2)%d) R := by
  let U := S.filter fun p => 0 < strength t v p
  have heq : ∑ p ∈ U, strength t v p = ∑ p ∈ S, strength t v p := by
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hn
    have hle : strength t v p ≤ 0 := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hp,h⟩)
    exact le_antisymm hle (le_max_right _ _)
  rw [← heq]
  let F := weightAt t d k ((v.1+k*v.2)%d) R
  have hw : window9.Nodup := List.Nodup.product (by decide) (by decide)
  unfold sample
  rw [← List.sum_toFinset _ hw]
  calc
    _ = ∑ u ∈ U.image (fun p => p-v), F u := by
      rw [sum_image (by intro x _ y _ h; exact (sub_left_inj).mp h)]
      apply sum_congr rfl
      intro p hp
      have hmem := hs p (mem_filter.mp hp).1
      have he : ((v.1+k*v.2)%d+(p.1-v.1)+k*(p.2-v.2))%d = (p.1+k*p.2)%d := by
        rw [add_assoc _ (p.1-v.1),Int.emod_add_emod,show v.1+k*v.2+(p.1-v.1+k*(p.2-v.2)) = p.1+k*p.2 by ring]
      simp only [F,weightAt,Prod.fst_sub,Prod.snd_sub,he,if_pos hmem,
        strength,man,zero_sub,abs_neg,abs_sub_comm p.1 v.1,abs_sub_comm p.2 v.2]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro u hu
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
        have h := (mem_filter.mp hp).2
        unfold strength man at h
        rw [List.mem_toFinset]
        change (p.1-v.1,p.2-v.2) ∈ axis9 ×ˢ axis9
        rw [List.mem_product]
        have h1 := abs_nonneg (v.1-p.1)
        have h2 := abs_nonneg (v.2-p.2)
        exact ⟨axis_mem _ (by rw [abs_sub_comm]; omega),
          axis_mem _ (by rw [abs_sub_comm]; omega)⟩
      · intro p _ _
        unfold F weightAt strength
        split <;> omega

lemma five_fails (e : ℤ) : ¬ Broadcast (standard 20 e) 5 4 := by
  rw [standard_eq]
  let k := ((-e)%20).toNat
  have hk : k < 20 := by unfold k; omega
  have hk' : (k:ℤ) = (-e)%20 := by unfold k; omega
  have h := of_decide_eq_true (List.all_eq_true.mp checked_slopes k (List.mem_range.mpr hk))
  let r := badClass[k]?.getD 0
  intro hb
  obtain ⟨S,hs,hl⟩ := hb (r,0)
  have hu := sample_upper (by decide : 5 ≤ 5) 20 k [0] (r,0) S (by
    intro p hp
    have hp' := stripe_mem.mp (hs p hp)
    norm_num at hp'
    rw [List.mem_singleton,hk']
    rw [Int.add_emod,Int.mul_emod,Int.emod_emod,← Int.mul_emod,← Int.add_emod]
    simpa only [neg_mul] using hp')
  have he : sample 5 20 k ((r+↑k*0)%20) [0] = sample 5 20 k r [0] := by
    unfold sample
    congr 2
    funext p
    simp only [mul_zero,add_zero,weightAt,add_assoc,Int.emod_add_emod]
  rw [he] at hu
  exact (not_lt.mpr (hl.trans hu)) h

def optimalStandard (t : ℕ) :=
  ∃ d : ℕ, 0 < d ∧ ∃ e : ℤ, Broadcast (standard d e) t 4 ∧
    limsup (ratio (standard d e)) atTop = upperDelta t 4

lemma odd_fails (n : ℕ) (hn : 3 ≤ n) : ¬ optimalStandard (2*n+1) := by
  rintro ⟨d,hd,e,hb,he⟩
  obtain ⟨p,b,hp⟩ := theorem_11.2.2.2.2 _ (by omega : 6 ≤ 2*n+1) _ hb
    (standard_period hd e) he
  have hm : ((d:ℤ)*0+e*(p.2+1),p.2+1) ∈ standard d e := ⟨0,p.2+1,rfl⟩
  rw [hp] at hm
  obtain ⟨_,⟨i,j,rfl⟩,h⟩ := hm
  have hh := congrArg Prod.snd h
  have ht : ((↑(2*n+1-2:ℕ)):ℤ) = 2*(n:ℤ)-1 := by omega
  have hf : (2*(n:ℤ)-1-1)*i+(2*(n:ℤ)-1+1)*j = 2*((n-1:ℤ)*i+n*j) := by ring
  change p.2 + (if b then -(node (2*n+1-2) i j).2 else (node (2*n+1-2) i j).2) = p.2+1 at hh
  simp only [node,ht,hf] at hh
  split at hh <;> omega

theorem proposition_51 {t : ℕ} (ht : 0 < t) :
    optimalStandard t ↔ 4 ≤ t ∧ Even t := by
  constructor
  · intro ho
    obtain ⟨d,hd,e,hb,he⟩ := ho
    rw [(standard_limit hd e).limsup_eq] at he
    have hpos : 0 < (d:ℝ) := by exact_mod_cast hd
    have h4 : 4 ≤ t := by
      by_contra! hl
      rcases (show t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl|rfl|rfl
      · exact theorem_11.1 _ hb
      · rw [theorem_11.2.1.1] at he
        field_simp at he
        norm_cast at he; omega
      · rw [theorem_11.2.2.1.1] at he
        field_simp at he
        norm_cast at he; omega
    refine ⟨h4,?_⟩
    rw [Nat.even_iff]
    by_contra hx
    by_cases h5 : t = 5
    · subst t
      rw [(theorem_11.2.2.2.1 5 (by decide)).1] at he
      norm_num at he
      field_simp at he
      have hd20 : d = 20 := by exact_mod_cast (show (d:ℝ) = 20 by linarith)
      subst d
      exact five_fails e hb
    · apply odd_fails (t/2) (by omega)
      rw [show 2*(t/2)+1 = t by omega]
      exact ⟨d,hd,e,hb,(standard_limit hd e).limsup_eq.trans he⟩
  · rintro ⟨ht4,ht2⟩
    let n := (t-2)/2
    have h : t = 2*n+2 := by rw [Nat.even_iff] at ht2; unfold n;omega
    refine ⟨2*(2*n)^2+2,by omega,-(4*(n:ℤ)^2+2*n+1),?_⟩
    rw [← even_standard n,h]
    refine ⟨pattern_broadcast (by omega),(reaches_density _).limsup_eq.trans ?_⟩
    rw [(theorem_11.2.2.2.1 _ (by omega : 4 ≤ 2*n+2)).1]
    push_cast; ring
#print axioms proposition_51
#print axioms example_signals
end DemandFour
