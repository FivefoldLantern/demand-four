import Tips
import Mathlib.Algebra.Ring.Periodic

/-! Equality in the excess argument forces pointwise equality on periodic sets. -/
namespace DemandFour.Tips
open Finset Filter
open scoped Classical
set_option maxHeartbeats 2000000

def repeats (m : ℤ) (f : Site → ℤ) := ∀ x y : ℤ, Function.Periodic f (x*m,y*m)

lemma repeats_of_period {T : Set Site} (h : twoPeriods T) : ∃ m, 0 < m ∧ repeats m (ind T) := by
  obtain ⟨m,hm,h⟩ := h
  have hx : Function.Periodic (ind T) (m,0) := by
    rintro ⟨x,y⟩
    simp [ind,(h x y).1]
  have hy : Function.Periodic (ind T) (0,m) := by
    rintro ⟨x,y⟩
    simp [ind,(h x y).2]
  refine ⟨m,hm,fun x y => ?_⟩
  simpa [Prod.smul_mk, zsmul_eq_mul] using (hx.zsmul x).add_period (hy.zsmul y)

lemma equal_at {m : ℤ} (hm : 0 < m) {W : Window} {d : ℝ} {f g : Site → ℤ}
    (hf : Has W f d) (hg : Has W g d) (h : ∀ v, f v ≤ g v)
    (hr : repeats m f) (hs : repeats m g) (u : Site) : f u = g u := by
  by_contra ne
  let T := {v | f v < g v}
  obtain ⟨x,hx⟩ := indHas W T
  have hx0 : x ≤ 0 := by
    have e : ∀ v, ind T v ≤ g v - f v := by
      intro v
      have he : v ∈ T ↔ f v < g v := Iff.rfl
      rw [ind,he]
      have := h v
      split <;> omega
    simpa using hx.mono (hg.sub hf) e
  have hc (v : Site) : 1 ≤ ∑ p ∈ box m.toNat, ind T (v+p) := by
    let i := u.1-v.1
    let j := u.2-v.2
    let p : Site := (i%m,j%m)
    have hp : p ∈ box m.toNat := by
      rw [in_box]
      dsimp [p]
      have hi := Int.emod_nonneg i hm.ne'
      have hi' := Int.emod_lt_of_pos i hm
      have hj := Int.emod_nonneg j hm.ne'
      have hj' := Int.emod_lt_of_pos j hm
      omega
    have he : v+p = u + ((-(i/m))*m, (-(j/m))*m) := by
      apply Prod.ext
      · simp only [Prod.fst_add,p]
        have hi := Int.emod_add_mul_ediv i m
        change _ = u.1 + -(i/m)*m
        have hi' : i = u.1-v.1 := rfl
        linarith
      · simp only [Prod.snd_add,p]
        have hj := Int.emod_add_mul_ediv j m
        have hj' : j = u.2-v.2 := rfl
        linarith
    have hT : v+p ∈ T := by
      change f (v+p) < g (v+p)
      rw [he,hr _ _ u,hs _ _ u]
      exact lt_of_le_of_ne (h u) ne
    apply le_trans _ (single_le_sum (f:=fun q => ind T (v+q)) (fun _ _ => (ind_le _ _).1) hp)
    simp [ind,hT]
  have hv := (hasConst W 1).mono (hasSum (s:=box m.toNat) (X:=fun _ => x)
    (F:=fun p v => ind T (v+p)) (fun i _ => hx.translate i)) hc
  have hl : (∑ _p ∈ box m.toNat, x) ≤ 0 := sum_nonpos fun _ _ => hx0
  norm_num at hv hl
  linarith

variable {T : Set Site} {m : ℤ} {a t : ℕ}

lemma recv_repeats (hr : repeats m (ind T)) : repeats m (recv T t) := by
  intro x y u
  unfold recv
  apply sum_congr rfl
  intro p _
  rw [add_right_comm u _ p,hr x y (u+p)]

lemma hot_repeats (hr : repeats m (ind T)) : repeats m (ind (hot T t)) := by
  intro x y u
  have h (v : Site) : v ∈ hot T t ↔ 0 < recv T t v-4 := Iff.rfl
  simp only [ind,h,recv_repeats hr x y u]

lemma load_repeats (hr : repeats m (ind T)) (b : Site) : repeats m (loadAt T t b) := by
  intro x y u
  unfold loadAt tipSum
  rw [hr x y u]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [show u+(x*m,y*m)+b-p = u+b-p+(x*m,y*m) by abel,hot_repeats hr x y (u+b-p)]

lemma charge_repeats (hr : repeats m (ind T)) (b : Site) : repeats m (charge T t b) := by
  intro x y u
  unfold charge width
  rw [hot_repeats hr x y u]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [show u+(x*m,y*m)-b+p = u-b+p+(x*m,y*m) by abel,hr x y (u-b+p)]

lemma budget_repeats (hr : repeats m (ind T)) (b : Site) : repeats m (budget T t b) := by
  intro x y u
  unfold budget excess
  rw [show u+(x*m,y*m)-b = u-b+(x*m,y*m) by abel,hot_repeats hr x y u,
    hot_repeats hr x y (u-b),recv_repeats hr x y (u-b)]

theorem tight (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4) (hp : twoPeriods T)
    (hd : limsup (ratio T) atTop = 1/(2*(a:ℝ)^2+2)) :
    (∀ p ∈ T, terminal T a p) ∧ (∀ v, recv T (a+2) v ≤ 6) := by
  obtain ⟨m,hm,hr⟩ := repeats_of_period hp
  obtain ⟨W,h⟩ := lowerWindow T
  have he := le_antisymm (liminf_le_limsup (bAbove T) (bBelow T) |>.trans hd.le)
    ((exact_large ha).2.2 T hf)
  rw [he] at h
  have hl : tipLaw T (a+2) (east a) := fun _ hv => (eastern ha hf hv).1
  obtain ⟨c,e,hc,hc',he',h1,h2,h3⟩ := charge_inequalities ha hf hl h
  have H : (8*(a:ℝ)^2+12)*(1/(2*(a:ℝ)^2+2))-4 = 4*(1/(2*(a:ℝ)^2+2)) := by
    field_simp
    ring
  rw [H] at h3
  have ce : e = c := le_antisymm (h3.trans h1) h2
  rw [ce] at he'
  have heq := h.scale 4
  rw [Int.cast_ofNat,le_antisymm h1 (h2.trans h3)] at heq
  constructor
  · intro p hpt
    have hrep : repeats m (fun v => 4*ind T v) := by
      intro x y u
      simp only [hr x y u]
    have eq := equal_at hm heq hc (load_le hl) hrep (load_repeats hr _) p
    apply (eastern ha hf hpt).2
    simpa [loadAt,ind,hpt] using eq.symm
  intro v
  have eq := equal_at hm hc' he' (fun u => (charge_le (by omega) hf (east a) u).1)
    (charge_repeats hr _) (budget_repeats hr _) (v+east a)
  have hn := (charge_le (by omega) hf (east a) (v+east a)).2
  have hx : ¬ 3 ≤ excess T (a+2) (v+east a-east a) := fun h => (hn h).ne eq
  rw [add_sub_cancel_right,excess] at hx
  omega

#print axioms tight
end DemandFour.Tips
