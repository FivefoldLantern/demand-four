import Cycle
namespace DemandFour.Tips
open Finset Filter
open scoped Classical
set_option maxHeartbeats 3000000
variable {T : Set Site} {a : ℕ} {p q : Site}

lemma precise_next (ha : 4 ≤ a) (hr : ∀ x ∈ T, ∀ y ∈ T, man x y ≠ 1) (hp : p ∈ T)
    (ht : terminal T a p) : ∃ b, hasNext T a b p := by
  obtain ⟨us,hs,h⟩ := ht
  simp only [forced,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at hs
  rcases hs with (((⟨h1,h2⟩ | ⟨h1,h2⟩) | ⟨⟨h1,h2⟩,h3⟩) | ⟨⟨h1,h2⟩,h3⟩)
  · have hx : p+east a+(-2,(a:ℤ)+2) ∈ T := by
      apply present_point (h _ h1) <;> first | decide | simp only [valid,code,clip,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; omega
    have hy : p+east a+(-1,(a:ℤ)+2) ∈ T := by
      apply present_point (h _ h2) <;> first | decide | simp only [valid,code,clip,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; omega
    exact (hr _ hx _ hy (by simp only [man,abs_eq_max_neg,Prod.fst_add,Prod.snd_add];omega)).elim
  · have hx : p+east a+(-2,-((a:ℤ)+2)) ∈ T := by
      apply present_point (h _ h1) <;> first | decide | simp only [valid,code,clip,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; omega
    have hy : p+east a+(-1,-((a:ℤ)+2)) ∈ T := by
      apply present_point (h _ h2) <;> first | decide | simp only [valid,code,clip,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; omega
    exact (hr _ hx _ hy (by simp only [man,abs_eq_max_neg,Prod.fst_add,Prod.snd_add];omega)).elim
  · refine ⟨true,hp,?_,?_,?_⟩
    · apply present_point (h _ h1) <;> first | decide | simp [u,east,valid,code,clip,abs_eq_max_neg]; omega
    · apply present_point (h _ h2) <;> first | decide | simp [v,east,valid,code,clip,abs_eq_max_neg]; omega
    · apply present_point (h _ h3) <;> first | decide | simp [u,v,east,valid,code,clip,abs_eq_max_neg]; omega
  · refine ⟨false,hp,?_,?_,?_⟩
    · apply present_point (h _ h1) <;> first | decide | simp [u,east,valid,code,clip,abs_eq_max_neg]; omega
    · apply present_point (h _ h2) <;> first | decide | simp [v,east,valid,code,clip,abs_eq_max_neg]; omega
    · apply present_point (h _ h3) <;> first | decide | simp [u,v,east,valid,code,clip,abs_eq_max_neg]; omega

theorem exactly_four (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4) (hp : twoPeriods T)
    (hd : limsup (ratio T) atTop = 1/(2*(a:ℝ)^2+2)) :
    ∀ p ∈ T, tipSum T (a+2) (east a) p = 4 := by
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
  · intro p hpt
    have hrep : repeats m (fun v => 4*ind T v) := by
      intro x y u
      simp only [hr x y u]
    have eq := equal_at hm heq hc (load_le hl) hrep (load_repeats hr _) p
    simpa [loadAt,ind,hpt] using eq.symm

/-- The no-adjacency condition alone suffices for the second assertion. -/
theorem lemma_41 (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4) (hp : p ∈ T) :
    4 ≤ tipSum T (a+2) (east a) p ∧
      (tipSum T (a+2) (east a) p = 4 →
        (∀ x ∈ T, ∀ y ∈ T, man x y ≠ 1) → ∃ b, hasNext T a b p) := by
  have h := eastern ha hf hp
  exact ⟨h.1,fun he hn => precise_next ha hn hp (h.2 he)⟩

lemma common_site (h : man p q ≤ 4) :
    ∃ w, man p w ≤ 2 ∧ man q w ≤ 2 := by
  let x := min |p.1-q.1| 2
  let y := min |p.2-q.2| (2-x)
  refine ⟨(if p.1 ≤ q.1 then p.1+x else p.1-x,
    if p.2 ≤ q.2 then p.2+y else p.2-y),?_⟩
  simp only [man,y,x,abs_eq_max_neg] at *
  split_ifs <;> omega

theorem equality_geometry (ha : 4 ≤ a) (hf : Broadcast T (a+2) 4)
    (hp : twoPeriods T) (hd : limsup (ratio T) atTop = 1/(2*(a:ℝ)^2+2)) :
    (∀ x, excess T (a+2) x ≤ 2) ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → 5 ≤ man x y) ∧
    ∀ x ∈ T, ∃ b, x+u a b ∈ T ∧ x+v a b ∈ T ∧ x-u a b ∈ T ∧ x-v a b ∈ T := by
  obtain ⟨ht,hr⟩ := tight ha hf hp hd
  refine ⟨fun x => by unfold excess; linarith [hr x],?_,?_⟩
  · intro x hx y hy hne
    by_contra! h
    obtain ⟨w,h1,h2⟩ := common_site (show man x y ≤ 4 by omega)
    exact hne (separate_at ha hr hx hy h1 h2)
  · intro x hx
    obtain ⟨b,hb⟩ := Tips.next ha hr hx (ht x hx)
    have incl := included ha hr ht hb hp
    refine ⟨b,hb.2.1,hb.2.2.1,incl ?_,incl ?_⟩
    · refine ⟨_,⟨0,1,rfl⟩,?_⟩
      cases b <;> ext <;> simp [flipY,node,u] <;> ring
    · refine ⟨_,⟨-1,0,rfl⟩,?_⟩
      cases b <;> ext <;> simp [flipY,node,v] <;> ring

#print axioms lemma_41
#print axioms exactly_four
#print axioms equality_geometry
end DemandFour.Tips
