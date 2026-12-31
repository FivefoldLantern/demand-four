import Small

/-! Translation-invariant averaging on the square lattice. Choosing the filter
along the lower density avoids a periodicity assumption in the lower bounds. -/
noncomputable section
namespace DemandFour
open Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 1600000

structure Window where
  u : Ultrafilter ℕ
  far : (u : Filter ℕ) ≤ atTop

def avg (f : Site → ℤ) (n : ℕ) : ℝ := (↑(∑ v ∈ box n, f v) : ℝ)/(2*(n:ℝ)+1)^2

def Has (W : Window) (f : Site → ℤ) (b : ℝ) :=
  Tendsto (avg f) W.u (𝓝 b)

def ind (T : Set Site) (p : Site) : ℤ := if p ∈ T then 1 else 0

lemma avgInd (T : Set Site) : avg (ind T) = ratio T := by
  ext n
  simp only [avg,ind,sum_boole,ratio,live,Int.cast_natCast]

lemma lowerWindow (T : Set Site) : ∃ W, Has W (ind T) (liminf (ratio T) atTop) := by
  obtain ⟨u,hu,h⟩ := mapClusterPt_iff_ultrafilter.mp (MapClusterPt.liminf (cbBelow T) (bBelow T))
  exact ⟨⟨u,hu⟩, by rw [Has,avgInd]; exact h⟩

lemma indHas (W : Window) (T : Set Site) : ∃ b, Has W (ind T) b := by
  obtain ⟨x,_,h⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).ultrafilter_le_nhds'
    (W.u.map (ratio T)) (by
      change {n | ratio T n ∈ Set.Icc (0:ℝ) 1} ∈ (W.u : Filter ℕ)
      exact Eventually.of_forall (ratio_bounds T))
  exact ⟨x,by rw [Has,avgInd]; exact h⟩

variable {W : Window} {f g : Site → ℤ} {x y : ℝ}

lemma Has.congr (h : Has W f x) (e : ∀ v, f v = g v) : Has W g x := funext e ▸ h

lemma hasConst (W : Window) (b : ℤ) : Has W (fun _ => b) b := by
  refine (tendsto_const_nhds (x:=(b:ℝ))).congr ?_
  intro n
  rw [avg,sum_const,box_card,nsmul_eq_mul]
  push_cast
  field_simp

lemma Has.add (h : Has W f x) (k : Has W g y) : Has W (fun v => f v + g v) (x+y) := by
  unfold Has at *
  exact (h.add k).congr (by intro n; simp [avg,sum_add_distrib,add_div])

lemma Has.sub (h : Has W f x) (k : Has W g y) : Has W (fun v => f v - g v) (x-y) := by
  unfold Has at *
  exact (h.sub k).congr (by intro n; simp [avg,sum_sub_distrib,sub_div])

lemma Has.scale (h : Has W f x) (b : ℤ) : Has W (fun v => b * f v) (b*x) := by
  unfold Has at *
  exact (tendsto_const_nhds.mul h).congr (by intro n; simp [avg,← mul_sum,mul_div_assoc])

lemma hasSum {α : Type} {s : Finset α} {F : α → Site → ℤ} {X : α → ℝ}
    (h : ∀ i ∈ s, Has W (F i) (X i)) :
    Has W (fun v => ∑ i ∈ s, F i v) (∑ i ∈ s, X i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasConst W 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Has.mono (h : Has W f x) (k : Has W g y) (e : ∀ v, f v ≤ g v) : x ≤ y := by
  exact le_of_tendsto_of_tendsto h k (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (Int.cast_le.mpr (sum_le_sum fun i _ => e i)) (sq_nonneg _))

lemma avg_translate {b : ℤ} (hn : ∀ v, 0 ≤ f v) (hb : ∀ v, f v ≤ b)
    {p : Site} {k : ℕ} (hp : p ∈ box k) (n : ℕ) :
    avg (fun v => f (v+p)) n ≤ avg f n + (edgeRatio 1 (2*(k:ℝ)) n - 1)*b := by
  let s := (box n).image (fun v => v+p)
  have hs : s ⊆ box (n+k) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [in_box] at hu hp ⊢
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  have hr : box n ⊆ box (n+k) := by
    intro u hu
    rw [in_box] at hu ⊢
    omega
  have h : ∑ v ∈ box n, f (v+p) ≤ ∑ v ∈ box n, f v +
      (((2*(n+k)+1)^2:ℕ) - ((2*n+1)^2:ℕ) : ℤ)*b := by
    have h1 := sum_le_sum_of_subset_of_nonneg hs (f:=f) fun v _ _ => hn v
    unfold s at h1
    rw [sum_image (by intro a _ c _ h; exact add_right_cancel h)] at h1
    apply h1.trans
    rw [← sum_sdiff hr, add_comm]
    apply add_le_add_right
    have h2 := sum_le_card_nsmul (box (n+k) \ box n) f b (fun v _ => hb v)
    rw [nsmul_eq_mul,card_sdiff_of_subset hr, Nat.cast_sub (card_le_card hr),box_card,box_card] at h2
    exact h2
  have hreal := Int.cast_le (R:=ℝ) |>.mpr h
  push_cast at hreal
  unfold avg edgeRatio
  rw [Nat.cast_one,one_mul]
  have d : (0:ℝ) < (2*(n:ℝ)+1)^2 := by positivity
  field_simp
  push_cast
  linarith only [hreal]

lemma Has.shift (h : Has W f x) (hn : ∀ v, 0 ≤ f v) {b : ℤ} (hb : ∀ v, f v ≤ b)
    (p : Site) : Has W (fun v => f (v+p)) x := by
  let k := p.1.natAbs + p.2.natAbs
  have hp : p ∈ box k := by rw [in_box]; unfold k; omega
  have hp' : -p ∈ box k := by rw [in_box]; simp only [Prod.fst_neg,Prod.snd_neg]; unfold k; omega
  have he := (edge_limit (D:=1) (by decide) (2*(k:ℝ))).mono_left W.far
  have h0 : Tendsto (fun n => (edgeRatio 1 (2*(k:ℝ)) n - 1)*b) W.u (𝓝 0) := by
    simpa using (he.sub (tendsto_const_nhds (x:=(1:ℝ)))).mul_const (b:ℝ)
  unfold Has at *
  have hu := h.add h0
  have hl := h.sub h0
  rw [add_zero] at hu
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (avg_translate hn hb hp)
  have e := avg_translate (f:=fun v => f (v+p)) (fun v => hn _) (fun v => hb _) hp' n
  simp only [neg_add_cancel_right] at e
  exact sub_le_iff_le_add.mpr e

lemma Has.translate (h : Has W (ind T) x) (p : Site) :
    Has W (fun v => ind T (v+p)) x :=
  h.shift (by intro v; unfold ind; split <;> omega)
    (b:=1) (by intro v; unfold ind; split <;> omega) p

#print axioms lowerWindow
#print axioms Has.translate
end DemandFour
