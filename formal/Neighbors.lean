import Equality

/-! East-facing patches suffice. Their common diagonal forces the sign at
both successor towers. -/
namespace DemandFour.Tips
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

def u (a : ℕ) (b : Bool) : Site := ((a:ℤ)-1, if b then (a:ℤ)+1 else -((a:ℤ)+1))
def v (a : ℕ) (b : Bool) : Site := ((a:ℤ)+1, if b then -((a:ℤ)-1) else (a:ℤ)-1)
def hasNext (T : Set Site) (a : ℕ) (b : Bool) (p : Site) :=
  p ∈ T ∧ p+u a b ∈ T ∧ p+v a b ∈ T ∧ p+u a b+v a b ∈ T

variable {T : Set Site} {a : ℕ} {p q : Site} {b : Bool}

lemma separate_at (ha : 4 ≤ a) (hr : ∀ w, recv T (a+2) w ≤ 6)
    (hp : p ∈ T) (hq : q ∈ T) {w : Site} (h1 : man p w ≤ 2) (h2 : man q w ≤ 2) :
    p = q := by
  by_contra he
  have hS : ∀ r ∈ ({p,q} : Finset Site), r ∈ T := by simp [hp,hq]
  have h := (recv_sub (v:=w) (t:=a+2) hS).trans (hr w)
  rw [sum_insert (by simpa using he),sum_singleton] at h
  have hs (r : Site) (hh : man r w ≤ 2) : cap (a+2) (r-w) = 4 := by
    simp only [cap,strength,man,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero] at *
    omega
  rw [hs p h1,hs q h2] at h
  omega

lemma present_point {z : ℕ} (hz : present T a p z)
    (q : Site) (hv : valid (a+2) (q-(p+east a))) (hc : code (a+2) (q-(p+east a)) = z)
    (hk : K z < 7) (hn : repeatable z = false) : q ∈ T := by
  obtain ⟨r,hr,hw,he⟩ := hz
  have eq := unique_code hw hv (he.trans hc.symm) (by rw [he]; exact hk) (by rw [he]; exact hn)
  exact sub_left_inj.mp eq ▸ hr

lemma next (ha : 4 ≤ a) (hr : ∀ w, recv T (a+2) w ≤ 6) (hp : p ∈ T)
    (ht : terminal T a p) : ∃ b, hasNext T a b p := by
  obtain ⟨us,hs,h⟩ := ht
  simp only [forced,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at hs
  rcases hs with (((⟨h1,h2⟩ | ⟨h1,h2⟩) | ⟨⟨h1,h2⟩,h3⟩) | ⟨⟨h1,h2⟩,h3⟩)
  · have hx : p+east a+(-2,(a:ℤ)+2) ∈ T := by
      apply present_point (h _ h1) <;> first | decide | simp only [valid,code,clip,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; omega
    have hy : p+east a+(-1,(a:ℤ)+2) ∈ T := by
      apply present_point (h _ h2) <;> first | decide | simp only [valid,code,clip,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; omega
    have e := separate_at ha hr hx hy (w:=p+east a+(-2,(a:ℤ)+2))
      (by simp [man]) (by simp only [man,abs_eq_max_neg,Prod.fst_add,Prod.snd_add]; omega)
    simp only [Prod.ext_iff,Prod.fst_add] at e
    omega
  · have hx : p+east a+(-2,-((a:ℤ)+2)) ∈ T := by
      apply present_point (h _ h1) <;> first | decide | simp only [valid,code,clip,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; omega
    have hy : p+east a+(-1,-((a:ℤ)+2)) ∈ T := by
      apply present_point (h _ h2) <;> first | decide | simp only [valid,code,clip,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; omega
    have e := separate_at ha hr hx hy (w:=p+east a+(-2,-((a:ℤ)+2)))
      (by simp [man]) (by simp only [man,abs_eq_max_neg,Prod.fst_add,Prod.snd_add]; omega)
    simp only [Prod.ext_iff,Prod.fst_add] at e
    omega
  · refine ⟨true,hp,?_,?_,?_⟩
    · apply present_point (h _ h1) <;> first | decide | simp [u,east,valid,code,clip,abs_eq_max_neg]; omega
    · apply present_point (h _ h2) <;> first | decide | simp [v,east,valid,code,clip,abs_eq_max_neg]; omega
    · apply present_point (h _ h3) <;> first | decide | simp [u,v,east,valid,code,clip,abs_eq_max_neg]; omega
  · refine ⟨false,hp,?_,?_,?_⟩
    · apply present_point (h _ h1) <;> first | decide | simp [u,east,valid,code,clip,abs_eq_max_neg]; omega
    · apply present_point (h _ h2) <;> first | decide | simp [v,east,valid,code,clip,abs_eq_max_neg]; omega
    · apply present_point (h _ h3) <;> first | decide | simp [u,v,east,valid,code,clip,abs_eq_max_neg]; omega

lemma propagate (ha : 4 ≤ a) (hr : ∀ w, recv T (a+2) w ≤ 6)
    (ht : ∀ r ∈ T, terminal T a r) (h : hasNext T a b p) :
    hasNext T a b (p+u a b) ∧ hasNext T a b (p+v a b) := by
  obtain ⟨c,hc⟩ := next ha hr h.2.1 (ht _ h.2.1)
  obtain ⟨d,hd⟩ := next ha hr h.2.2.1 (ht _ h.2.2.1)
  have h1 : c = b := by
    by_contra he
    have eq := separate_at ha hr h.2.2.2 hc.2.1
      (w:=p+u a b+((a:ℤ),if b then -(a:ℤ) else (a:ℤ)))
      (by cases b <;> simp [man,u,v,abs_eq_max_neg])
      (by cases b <;> cases c <;> simp [man,u,v,abs_eq_max_neg] at *)
    simp only [Prod.ext_iff,Prod.fst_add,u,v] at eq
    omega
  have h2 : d = b := by
    by_contra he
    have eq := separate_at ha hr h.2.2.2 hd.2.2.1
      (w:=p+v a b+((a:ℤ),if b then (a:ℤ) else -(a:ℤ)))
      (by cases b <;> simp [man,u,v,abs_eq_max_neg] <;> omega)
      (by cases b <;> cases d <;> simp [man,u,v,abs_eq_max_neg] at *)
    simp only [Prod.ext_iff,Prod.fst_add,u,v] at eq
    omega
  subst c
  subst d
  exact ⟨hc,hd⟩
#print axioms propagate
end DemandFour.Tips
