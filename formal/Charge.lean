import Mean

/-! Excess accounting on arbitrary broadcasts. -/
noncomputable section
namespace DemandFour
open Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 2000000

def cap (t : ℕ) (p : Site) := min (strength t p 0) 4
def recv (T : Set Site) (t : ℕ) (v : Site) :=
  ∑ p ∈ diamond 0 t, cap t p * ind T (v+p)
def excess (T : Set Site) (t : ℕ) (v : Site) := recv T t v - 4
def hot (T : Set Site) (t : ℕ) := {v | 0 < excess T t v}
def width (T : Set Site) (v : Site) := ∑ p ∈ diamond 0 3, ind T (v+p)
def tipSum (T : Set Site) (t : ℕ) (b v : Site) :=
  ∑ p ∈ diamond 0 3, ind (hot T t) (v+b-p)
def charge (T : Set Site) (t : ℕ) (b v : Site) :=
  ind (hot T t) v * width T (v-b)

lemma ind_le (T : Set Site) (v : Site) : 0 ≤ ind T v ∧ ind T v ≤ 1 := by
  unfold ind
  split <;> omega

lemma diamond_mem {u v : Site} {m : ℕ} : v ∈ diamond u m ↔ man v u ≤ m := by
  refine ⟨?_,diamond_covers _ _ _⟩
  induction m with
  | zero => simp [diamond,man]; rintro rfl; simp
  | succ m ih =>
    intro h
    rw [diamond,mem_union] at h
    rcases h with h|h
    · exact le_trans (ih h) (by omega)
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp h
    simp only [ring4,mem_insert,mem_singleton,Prod.ext_iff] at hv
    rw [mem_range] at hi
    simp only [man,abs_eq_max_neg]
    omega

lemma cap_nn (t : ℕ) (p : Site) : 0 ≤ cap t p := by unfold cap strength; omega

lemma strength_shift (t : ℕ) (v p : Site) : strength t v p = strength t (p-v) 0 := by
  simp only [strength,man, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,sub_zero]
  rw [abs_sub_comm v.1,abs_sub_comm v.2]

lemma recv_sub {T : Set Site} {t : ℕ} {v : Site} {S : Finset Site}
    (hS : ∀ p ∈ S, p ∈ T) : ∑ p ∈ S, cap t (p-v) ≤ recv T t v := by
  let U := S.filter fun p => man (p-v) 0 ≤ t
  have he : ∑ p ∈ U, cap t (p-v) = ∑ p ∈ S, cap t (p-v) := by
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hpu
    have h : ¬ man (p-v) 0 ≤ t := fun h => hpu (mem_filter.mpr ⟨hp,h⟩)
    unfold cap strength
    omega
  rw [← he]
  have hs : U.image (fun p => p-v) ⊆ diamond 0 t := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact diamond_mem.mpr (mem_filter.mp hq).2
  unfold recv
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    mul_nonneg (cap_nn t p) (ind_le T _).1))
  rw [sum_image (by intro a _ b _ h; exact sub_left_inj.mp h)]
  apply sum_le_sum
  intro p hp
  simp [ind,hS p (mem_filter.mp hp).1]

lemma recv_four {T : Set Site} {t : ℕ} (ht : Broadcast T t 4) (v : Site) :
    4 ≤ recv T t v := by
  obtain ⟨S,hS,hs⟩ := ht v
  refine le_trans ?_ (recv_sub (t:=t) (v:=v) hS)
  by_cases h : ∃ p ∈ S, 4 ≤ strength t v p
  · obtain ⟨p,hp,he⟩ := h
    rw [strength_shift] at he
    exact le_trans (by unfold cap; omega) (single_le_sum (f:=fun q => cap t (q-v))
      (fun q _ => cap_nn _ _) hp)
  push Not at h
  norm_num at hs
  refine hs.trans (sum_le_sum ?_)
  intro p hp
  have he := h p hp
  rw [strength_shift] at he ⊢
  unfold cap
  omega

lemma mass {a : ℕ} (ha : 4 ≤ a) :
    ∑ p ∈ diamond 0 (a+2), cap (a+2) p ≤ 8*(a:ℤ)^2+12 := by
  let s := diamond 0 (a+2)
  let f := fun (m : ℕ) (p : Site) => if p ∈ diamond 0 m then (1:ℤ) else 0
  have h (m : ℕ) : ∑ p ∈ s, f m p ≤ 1+2*(m:ℤ)*(m+1) := by
    unfold f
    rw [sum_boole]
    have hs : s.filter (· ∈ diamond 0 m) ⊆ diamond 0 m := fun u hu => (mem_filter.mp hu).2
    exact_mod_cast (card_le_card hs).trans (diamond_card 0 m)
  have h1 : ∑ p ∈ s, cap (a+2) p ≤ ∑ p ∈ s, (f (a+1) p+f a p+f (a-1) p+f (a-2) p) := by
    apply sum_le_sum
    intro p _
    simp only [cap,strength,f,diamond_mem]
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at h1
  have h2 := h1.trans (add_le_add (add_le_add (add_le_add (h (a+1)) (h a)) (h (a-1))) (h (a-2)))
  rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 2 ≤ a)] at h2
  push_cast at h2
  exact h2.trans (by apply le_of_eq; ring)

lemma width_bound {t : ℕ} (ht : 6 ≤ t) (T : Set Site) (v : Site) :
    3*width T v ≤ recv T t v := by
  have hs : diamond (0:Site) 3 ⊆ diamond 0 t := by
    intro u hu
    rw [diamond_mem] at hu ⊢
    omega
  unfold width recv
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    mul_nonneg (cap_nn t p) (ind_le T _).1))
  apply sum_le_sum
  intro p hp
  rw [diamond_mem] at hp
  apply mul_le_mul_of_nonneg_right _ (ind_le T _).1
  unfold cap strength
  omega

lemma charge_le {t : ℕ} (ht : 6 ≤ t) {T : Set Site} (hf : Broadcast T t 4) (b v : Site) :
    charge T t b v ≤ ind (hot T t) v + (excess T t (v-b) - ind (hot T t) (v-b)) ∧
    (3 ≤ excess T t (v-b) →
      charge T t b v < ind (hot T t) v + (excess T t (v-b) - ind (hot T t) (v-b))) := by
  have h := width_bound ht T (v-b)
  have h' := recv_four hf (v-b)
  unfold charge
  have he (p : Site) : p ∈ hot T t ↔ 0 < recv T t p - 4 := Iff.rfl
  simp only [ind,he,excess]
  split_ifs <;> simp_all only [one_mul,zero_mul] <;> omega




def tipLaw (T : Set Site) (t : ℕ) (b : Site) := ∀ p ∈ T, 4 ≤ tipSum T t b p
def loadAt (T : Set Site) (t : ℕ) (b v : Site) := ind T v * tipSum T t b v
def budget (T : Set Site) (t : ℕ) (b v : Site) :=
  ind (hot T t) v + (excess T t (v-b) - ind (hot T t) (v-b))

variable {W : Window} {T : Set Site} {d : ℝ}

lemma excess_has (h : Has W (ind T) d) (t : ℕ) (b : Site) :
    Has W (fun v => excess T t (v-b)) ((↑(∑ p ∈ diamond 0 t, cap t p) : ℝ)*d-4) := by
  have hh := hasSum (s:=diamond 0 t) (F:=fun i v => cap t i * ind T (v + (-b+i)))
    (X:=fun i => (cap t i:ℝ)*d) (fun i _ => (h.translate (-b+i)).scale (cap t i))
  have hg := hh.sub (hasConst W 4)
  simpa only [excess,recv,sub_eq_add_neg,add_assoc,Int.cast_sum,sum_mul,Int.cast_ofNat] using hg

lemma has_budget (h : Has W (ind T) d) (t : ℕ) (b : Site) :
    Has W (budget T t b) ((↑(∑ p ∈ diamond 0 t, cap t p) : ℝ)*d-4) := by
  obtain ⟨x,hx⟩ := indHas W (hot T t)
  have he := hx.add ((excess_has h t b).sub (hx.translate (-b)))
  rw [add_sub_cancel] at he
  unfold budget
  simpa only [sub_eq_add_neg] using he

lemma charge_has (W : Window) (T : Set Site) (t : ℕ) (b : Site) :
    ∃ c, Has W (loadAt T t b) c ∧ Has W (charge T t b) c := by
  let F := fun p v => ind T v * ind (hot T t) (v+b-p)
  have ex (p : Site) : ∃ x, Has W (F p) x := by
    obtain ⟨x,hx⟩ := indHas W {v | v ∈ T ∧ v+b-p ∈ hot T t}
    refine ⟨x,hx.congr ?_⟩
    intro v
    simp [F,ind]
    split_ifs <;> simp_all
  choose X hx using ex
  refine ⟨∑ p ∈ diamond 0 3, X p, (hasSum (F:=F) (fun i _ => hx i)).congr ?_,?_⟩
  · intro v
    simp only [F,loadAt,tipSum,mul_sum]
  have hp (i v : Site) : 0 ≤ F i v ∧ F i v ≤ 1 := by
    unfold F ind
    split_ifs <;> omega
  refine (hasSum (F:=fun p v => F p (v+(-b+p))) (fun i _ =>
    (hx i).shift (fun v => (hp i v).1) (b:=1) (fun v => (hp i v).2) (-b+i))).congr ?_
  intro v
  simp only [F,charge,width,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm,show v+(-b+i)+b-i = v by abel, sub_eq_add_neg, add_assoc]

lemma load_le {t : ℕ} {b : Site} (hl : tipLaw T t b) (v : Site) :
    4*ind T v ≤ loadAt T t b v := by
  by_cases hv : v ∈ T
  · simpa [loadAt,ind,hv] using hl v hv
  simp [loadAt,ind,hv]

lemma charge_inequalities {a : ℕ} (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4)
    {b : Site} (hl : tipLaw T (a+2) b) (h : Has W (ind T) d) :
    ∃ c e, Has W (loadAt T (a+2) b) c ∧ Has W (charge T (a+2) b) c ∧
      Has W (budget T (a+2) b) e ∧ 4*d ≤ c ∧ c ≤ e ∧ e ≤ (8*(a:ℝ)^2+12)*d-4 := by
  obtain ⟨c,hc,hc'⟩ := charge_has W T (a+2) b
  have he := has_budget h (a+2) b
  refine ⟨c,_,hc,hc',he,?_,hc'.mono he (fun v => (charge_le (by omega) hf b v).1),?_⟩
  · simpa using (h.scale 4).mono hc (load_le hl)
  · have hn : 0 ≤ d := by simpa using (hasConst W 0).mono h (fun v => (ind_le T v).1)
    exact sub_le_sub (mul_le_mul_of_nonneg_right (by exact_mod_cast mass ha) hn) le_rfl

theorem lower_of_tip {a : ℕ} (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4)
    {b : Site} (hl : tipLaw T (a+2) b) : 1/(2*(a:ℝ)^2+2) ≤ liminf (ratio T) atTop := by
  obtain ⟨W,h⟩ := lowerWindow T
  obtain ⟨_,_,_,_,_,h1,h2,h3⟩ := charge_inequalities ha hf hl h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1,h2,h3]
#print axioms lower_of_tip
end DemandFour
