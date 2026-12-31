import TipSearch
import Digits
import Charge

namespace DemandFour.Tips
open Finset
open scoped Classical
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def pt (i : ℕ) : Site := points[i]?.getD (0,0)
def U (z : ℕ) : ℤ := ↑(z/70)-3
def V (z : ℕ) : ℤ := ↑(z/10%7)-3
def K (z : ℕ) : ℤ := ↑(z%10)-2
def allowed (z : ℕ) : Bool :=
  decide (3 ≤ |U z| ∨ 3 ≤ |V z| ∨ 6 ≤ K z + |U z| + |V z|)
def profile (z i : ℕ) : ℕ :=
  (min 4 (K z + |U z| + |V z| - |U z-(pt i).1| - |V z-(pt i).2|)).toNat

def test (z : ℕ) : Bool :=
  let v := pack 25 (profile z)
  !allowed z || 4 < hits (initial + v) ||
    (decide (K z < 7) && (List.range 25).all (fun i => profile z i == 0 || (candidates i).contains (z,v)))

theorem table : (List.range 490).all test = true := by decide +kernel

def anchor (i : ℕ) := (min 4 (2-(pt i).1-|(pt i).2|)).toNat
lemma initial_eq : initial = pack 25 anchor := by decide +kernel
lemma rep_eq : rep = ones 25 := by decide +kernel

lemma pt_bound (i : ℕ) (hi : i < 25) : |(pt i).1| + |(pt i).2| ≤ 3 := by
  have h : (List.range 25).all (fun j => decide (|(pt j).1|+|(pt j).2| ≤ 3)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

lemma pt_inj {i j : ℕ} (hi : i < 25) (hj : j < 25) (he : pt i = pt j) : i = j := by
  have h : (List.range 25).all (fun k => (List.range 25).all
      (fun l => decide (pt k = pt l → k = l))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)) he

def clip (x : ℤ) := max (-3) (min x 3)
def code (t : ℕ) (w : Site) :=
  70*(clip w.1 + 3).toNat + 10*(clip w.2+3).toNat +
    (min 7 ((t:ℤ)-|w.1|-|w.2|)+2).toNat

def valid (t : ℕ) (w : Site) := -2 ≤ (t:ℤ)-|w.1|-|w.2|

lemma decode {t : ℕ} {w : Site} (hw : valid t w) :
    code t w < 490 ∧ U (code t w) = clip w.1 ∧ V (code t w) = clip w.2 ∧
      K (code t w) = min 7 ((t:ℤ)-|w.1|-|w.2|) := by
  unfold valid at hw
  have hx : -3 ≤ clip w.1 ∧ clip w.1 ≤ 3 := by unfold clip; omega
  have hy : -3 ≤ clip w.2 ∧ clip w.2 ≤ 3 := by unfold clip; omega
  unfold U V K code
  omega

lemma code_allowed {t : ℕ} (ht : 6 ≤ t) {w : Site} (hw : valid t w) :
    allowed (code t w) = true := by
  obtain ⟨_,hx,hy,hk⟩ := decode hw
  rw [allowed,decide_eq_true_eq,hx,hy,hk]
  simp only [clip,abs_eq_max_neg]
  omega

lemma clip_id {x y : ℤ} (hy : |y| ≤ 3) : |clip x|-|clip x-y| = |x|-|x-y| := by
  simp only [clip,abs_eq_max_neg] at *
  omega

def give (t : ℕ) (w : Site) (i : ℕ) := (cap t (w-pt i)).toNat

lemma give_bound (t : ℕ) (w : Site) (i : ℕ) : give t w i ≤ 4 := by
  unfold give cap
  omega

lemma give_valid {t i : ℕ} {w : Site} (hi : i < 25) (hg : 0 < give t w i) : valid t w := by
  have hb := pt_bound i hi
  simp only [give,cap,strength,man, Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,
    sub_zero,abs_eq_max_neg] at hg
  simp only [valid,abs_eq_max_neg]
  simp only [abs_eq_max_neg] at hb
  omega

lemma give_eq {t : ℕ} {w : Site} (hw : valid t w) {i : ℕ} (hi : i < 25) :
    give t w i = profile (code t w) i := by
  obtain ⟨_,hx,hy,hk⟩ := decode hw
  have hb := pt_bound i hi
  have he := clip_id (x:=w.1) (y:=(pt i).1) (by linarith [abs_nonneg (pt i).2])
  have hf := clip_id (x:=w.2) (y:=(pt i).2) (by linarith [abs_nonneg (pt i).1])
  simp only [give,cap,strength,man,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,
    sub_zero,profile,hx,hy,hk]
  have h1 := abs_sub_le w.1 0 (pt i).1
  have h2 := abs_sub_le w.2 0 (pt i).2
  simp only [sub_zero,zero_sub,abs_neg] at h1 h2
  omega

lemma give_anchor {a : ℕ} (ha : 4 ≤ a) {i : ℕ} (hi : i < 25) :
    give (a+2) (-(a:ℤ),0) i = anchor i := by
  have hb := pt_bound i hi
  simp only [give,cap,strength,man,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,
    sub_zero,anchor,abs_eq_max_neg] at *
  omega

#print axioms table
end DemandFour.Tips
