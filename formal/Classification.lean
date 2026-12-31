import Neighbors

/-! Classification of doubly periodic minimizers. -/
namespace DemandFour
open Finset Filter Tips
open scoped Classical
set_option maxHeartbeats 2000000

def flipY (b : Bool) (x : Site) : Site := (x.1, if b then -x.2 else x.2)
def coset (a : ℕ) (p : Site) (b : Bool) := (fun x => p+flipY b x) '' pattern a

variable {T : Set Site} {a : ℕ} {p : Site} {b : Bool}

lemma coset_broadcast (ha : 4 ≤ a) (p : Site) (b : Bool) :
    Broadcast (coset a p b) (a+2) 4 := by
  intro w
  obtain ⟨S,hS,hs⟩ := pattern_broadcast (a:=a) (by omega) (flipY b (w-p))
  let F := fun x => p+flipY b x
  refine ⟨S.image F, ?_, ?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact ⟨x,hS x hx,rfl⟩
  have hi : Function.Injective F := by
    intro x y h
    have e : flipY b x = flipY b y := add_left_cancel h
    cases b <;> simpa [flipY,Prod.ext_iff] using e
  rw [sum_image hi.injOn]
  apply hs.trans
  apply sum_le_sum
  intro q _
  have he : man w (F q) = man (flipY b (w-p)) q := by
    cases b <;> simp only [man,F,flipY,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      abs_eq_max_neg] <;> simp <;> omega
  rw [strength,strength,he]

lemma no_extra (ha : 4 ≤ a) (hr : ∀ w, recv T (a+2) w ≤ 6)
    {U : Set Site} (hf : Broadcast U (a+2) 4) (hu : U ⊆ T) : T = U := by
  refine Set.Subset.antisymm ?_ hu
  intro w hw
  by_contra h
  have hs : 4 + recv U (a+2) w ≤ recv T (a+2) w := by
    have h0 : (0:Site) ∈ diamond 0 (a+2) := by rw [diamond_mem]; simp [man]; omega
    have he : (4:ℤ) = ∑ x ∈ diamond 0 (a+2), if x = 0 then 4 else 0 := by
      rw [sum_ite_eq',if_pos h0]
    rw [he,recv,recv,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hx : x = 0
    · subst x
      simp [cap,strength,man,ind,hw,h]
      omega
    rw [if_neg hx,zero_add]
    apply mul_le_mul_of_nonneg_left _ (cap_nn _ _)
    unfold ind
    split_ifs <;> first | omega | exact absurd (hu (by assumption)) (by assumption)
  have := recv_four hf w
  have := hr w
  omega

lemma forwards (ha : 4 ≤ a) (hr : ∀ w, recv T (a+2) w ≤ 6)
    (ht : ∀ r ∈ T, terminal T a r) (h : hasNext T a b p) (i j : ℕ) :
    hasNext T a b (p + i • v a b + j • u a b) := by
  induction j with
  | zero =>
    rw [zero_smul,add_zero]
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [succ_nsmul,← add_assoc]
      exact (propagate ha hr ht ih).2
  | succ j ih =>
    rw [succ_nsmul,← add_assoc]
    exact (propagate ha hr ht ih).1

lemma reduce_period {m : ℤ} (hm : 0 < m) (hr : repeats m (ind T)) (x y : Site) (k : ℤ) :
    ind T (x+k • y) = ind T (x+(k%m).toNat • y) := by
  have h : x+k • y = x+(k%m).toNat • y + ((k/m*y.1)*m,(k/m*y.2)*m) := by
    have he := Int.emod_add_mul_ediv k m
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    all_goals simp only [zsmul_eq_mul,nsmul_eq_mul, Int.cast_id, Int.toNat_of_nonneg (Int.emod_nonneg k hm.ne')]
    · linarith only [congrArg (fun z => z*y.1) he]
    · linarith only [congrArg (fun z => z*y.2) he]
  rw [h,hr _ _ _]

lemma included (ha : 4 ≤ a) (hr : ∀ w, recv T (a+2) w ≤ 6)
    (ht : ∀ r ∈ T, terminal T a r) (h : hasNext T a b p) (hp : twoPeriods T) :
    coset a p b ⊆ T := by
  obtain ⟨m,hm,hp'⟩ := repeats_of_period hp
  rintro _ ⟨_,⟨i,j,rfl⟩,rfl⟩
  have he : p+flipY b (node a i j) = p+i • v a b + (-j) • u a b := by
    cases b <;> ext <;> simp [flipY,node,u,v] <;> ring
  have h1 := (forwards ha hr ht h (i%m).toNat ((-j)%m).toNat).1
  have he' : ind T (p+flipY b (node a i j)) = 1 := by
    rw [he,reduce_period hm hp',add_right_comm p,reduce_period hm hp',add_right_comm p]
    rw [ind,if_pos h1]
  simpa [ind] using he'

theorem periodic_classification {a : ℕ} (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4)
    (hp : twoPeriods T) (hd : limsup (ratio T) atTop = upperDelta (a+2) 4) :
    ∃ p : Site, ∃ b : Bool, T = coset a p b := by
  obtain ⟨ht,hr⟩ := tight ha hf hp (hd.trans (exact_large ha).1)
  obtain ⟨S,hS,hs⟩ := hf 0
  have hn : S.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at hs
    omega
  obtain ⟨p,hp'⟩ := hn
  obtain ⟨b,hb⟩ := Tips.next ha hr (hS p hp') (ht p (hS p hp'))
  exact ⟨p,b,no_extra ha hr (coset_broadcast ha p b) (included ha hr ht hb hp)⟩

/-- Any two linearly independent integer periods supply a common axis period. -/
theorem axes_of_independent {u v : Site} (hu : Function.Periodic (ind T) u)
    (hv : Function.Periodic (ind T) v) (h : u.1*v.2-u.2*v.1 ≠ 0) : twoPeriods T := by
  let m := u.1*v.2-u.2*v.1
  have h1 : Function.Periodic (ind T) (m,0) := by
    rw [show ((m,0):Site) = v.2 • u + (-u.2) • v by ext <;> simp [m,zsmul_eq_mul] <;> ring]
    exact (hu.zsmul _).add_period (hv.zsmul _)
  have h2 : Function.Periodic (ind T) (0,m) := by
    rw [show ((0,m):Site) = (-v.1) • u + u.1 • v by ext <;> simp [m,zsmul_eq_mul] <;> ring]
    exact (hu.zsmul _).add_period (hv.zsmul _)
  have H {n : ℤ} (hn : 0 < n) (hx : Function.Periodic (ind T) (n,0))
      (hy : Function.Periodic (ind T) (0,n)) : twoPeriods T := by
    refine ⟨n,hn,fun x y => ?_⟩
    have hiff (p q : Site) (he : ind T p = ind T q) : p ∈ T ↔ q ∈ T := by
      unfold ind at he
      split_ifs at he <;> simp_all
    exact ⟨hiff _ _ (by simpa using hx (x,y)),hiff _ _ (by simpa using hy (x,y))⟩
  rcases lt_or_gt_of_ne h with hl|hl
  · exact H (neg_pos.mpr hl) (by simpa [m] using h1.neg) (by simpa [m] using h2.neg)
  exact H hl h1 h2

#print axioms periodic_classification
#print axioms axes_of_independent
end DemandFour
