import TipBridge

namespace DemandFour.Tips
open Finset Filter
open scoped Classical
set_option maxHeartbeats 2000000

def present (T : Set Site) (a : ℕ) (p : Site) (z : ℕ) : Prop :=
  ∃ q ∈ T, valid (a+2) (q-(p+east a)) ∧ code (a+2) (q-(p+east a)) = z
def terminal (T : Set Site) (a : ℕ) (p : Site) :=
  ∃ us : List ℕ, forced us = true ∧ ∀ z ∈ us, present T a p z

theorem walk_sound {T : Set Site} {a : ℕ} (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4)
    {p : Site} (hp : p ∈ T) (htip : tipSum T (a+2) (east a) p ≤ 4)
    (n : ℕ) (S : Finset Site) (us : List ℕ) (hS : ∀ q ∈ S, q ∈ T) (hpS : p ∈ S)
    (hs : S.card+n ≤ 11)
    (hu : ∀ z ∈ us, ∃ q ∈ S, valid (a+2) (q-(p+east a)) ∧ code (a+2) (q-(p+east a)) = z)
    (hw : walk n (pack 25 (total (a+2) (p+east a) S)) us = true) :
    tipSum T (a+2) (east a) p = 4 ∧ terminal T a p := by
  induction n generalizing S us with
  | zero =>
    have hb := tip_dominates (p:=p) (b:=east a)
      (fun i _ => total_bound (S:=S) (by omega) (a+2) (p+east a) i)
      (fun i _ => total_le hS (a+2) (p+east a) i)
    rw [walk,decide_eq_true_eq] at hw
    omega
  | succ n ih =>
    let f := total (a+2) (p+east a) S
    have hsmall (i : ℕ) : f i < 69 := total_bound (by omega) _ _ _
    have hb : (hits (pack 25 f):ℤ) ≤ tipSum T (a+2) (east a) p :=
      tip_dominates (fun i _ => hsmall i) (fun i _ => total_le hS _ _ i)
    have hle : ¬ 4 < hits (pack 25 f) := by omega
    change walk (n+1) (pack 25 f) us = true at hw
    rw [walk,if_neg hle] at hw
    let i := first 25 (pack 25 f)
    rcases first_low (n:=25) (f:=f) (fun i _ => by have := hsmall i; omega) with he | ⟨hi,hg⟩
    · simp only [he, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hw
      refine ⟨by omega, us,hw.2,?_⟩
      intro z hz
      obtain ⟨q,hq,e⟩ := hu z hz
      exact ⟨q,hS q hq,e⟩
    have he : i ≠ 25 := hi.ne
    simp only [show first 25 (pack 25 f) ≠ 25 from he, ↓reduceIte] at hw
    obtain ⟨q,hq,hn,hg'⟩ := more hf hg
    let w := q-(p+east a)
    let z := code (a+2) w
    have hv : valid (a+2) w := give_valid hi hg'
    obtain ⟨hc,hk⟩ := candidate ha hi hp hq (by intro e; exact hn (e ▸ hpS)) htip hg'
    have hnext := List.all_eq_true.mp hw (z,pack 25 (give (a+2) w)) hc
    have hn' : (!repeatable z && us.contains z) = false := by
      by_cases hz : z ∈ us
      · obtain ⟨u,hu',hv',he'⟩ := hu z hz
        cases e : repeatable z with
        | true => rfl
        | false =>
          have hh : q = u := sub_left_inj.mp (unique_code hv hv' he'.symm hk e)
          exact (hn (hh.symm ▸ hu')).elim
      simp [hz]
    rw [hn', Bool.false_or] at hnext
    refine ih (insert q S) (z::us) ?_ (mem_insert_of_mem hpS) ?_ ?_ ?_
    · intro u hu'
      rcases mem_insert.mp hu' with rfl|hu'
      · exact hq
      exact hS u hu'
    · rw [card_insert_of_notMem hn]
      omega
    · intro k h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨q,mem_insert_self _ _,hv,rfl⟩
      obtain ⟨u,hu',h'⟩ := hu k h
      exact ⟨u,mem_insert_of_mem hu',h'⟩
    · have eq : pack 25 (total (a+2) (p+east a) (insert q S)) =
          pack 25 f + pack 25 (give (a+2) w) := by
        rw [← pack_add]
        apply pack_congr
        intro j _
        rw [total,sum_insert hn,add_comm]
        rfl
      rw [eq]
      exact hnext

theorem eastern {T : Set Site} {a : ℕ} (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4)
    {p : Site} (hp : p ∈ T) :
    4 ≤ tipSum T (a+2) (east a) p ∧ (tipSum T (a+2) (east a) p = 4 → terminal T a p) := by
  by_cases h : tipSum T (a+2) (east a) p ≤ 4
  · have hw : walk 10 (pack 25 (total (a+2) (p+east a) {p})) [] = true := by
      have he : pack 25 (total (a+2) (p+east a) {p}) = initial := by
        rw [initial_eq]
        apply pack_congr
        intro i hi
        rw [total,sum_singleton,show p-(p+east a) = (-(a:ℤ),0) by simp [east],give_anchor ha hi]
      rw [he]
      exact checked
    obtain ⟨he,ht⟩ := walk_sound ha hf hp h 10 {p} [] (by simpa using hp) (by simp)
      (by simp) (by simp) hw
    exact ⟨he.ge,fun _ => ht⟩
  exact ⟨by omega,by omega⟩

theorem exact_large {a : ℕ} (ha : 4 ≤ a) :
    upperDelta (a+2) 4 = 1/(2*(a:ℝ)^2+2) ∧ attained (a+2) (1/(2*(a:ℝ)^2+2)) ∧
    ∀ T, Broadcast T (a+2) 4 → 1/(2*(a:ℝ)^2+2) ≤ liminf (ratio T) atTop := by
  have hl (T) (ht : Broadcast T (a+2) 4) : 1/(2*(a:ℝ)^2+2) ≤ liminf (ratio T) atTop :=
    lower_of_tip ha ht (b:=east a) (fun _ hp => (eastern ha ht hp).1)
  have hu := attained_large (a:=a) (by omega)
  exact ⟨exact_of_attained hu hl,hu,hl⟩

#print axioms eastern
#print axioms exact_large
end DemandFour.Tips
