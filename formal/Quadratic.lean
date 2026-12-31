import Packing

namespace DemandFour.Poly
open Finset
set_option maxHeartbeats 2000000

structure Problem where
  n : ℕ
  c : Vec
  b : ℕ → Vec
  q : ℕ
  k : ℕ
  r : ℕ → Vec
  target : ℕ → ℕ

def M : ℤ := 2^106
def C : ℤ := 2^115
def L : ℤ := 2^122

structure Valid (p : Problem) : Prop where
  size : p.n ≤ 85
  small : (p.q:ℤ) ≤ M
  linear : ∀ i < p.n, |p.c i| ≤ M
  quad : ∀ i < p.n, ∀ j < p.n, |p.b i j| ≤ M
  symm : ∀ i < p.n, ∀ j < p.n, p.b i j = p.b j i
  diag : ∀ i < p.n, p.b i i = 0
  rows : ∀ j < p.k, ∀ i < p.n, 0 ≤ p.r j i ∧ p.r j i ≤ 5

def dot (n : ℕ) (x y : Vec) := ∑ i ∈ range n, x i * y i
def Problem.score (p : Problem) (x : Vec) :=
  dot p.n x (fun i => 2*p.c i + dot p.n x (p.b i))
def Problem.gain (p : Problem) (y : Vec) (i : ℕ) := p.c i + dot p.n y (p.b i)
def Problem.low (p : Problem) (f y : Vec) (i : ℕ) :=
  2*p.gain y i + dot p.n f (fun j => min (p.b i j) 0)
def Problem.sat (p : Problem) (x : Vec) := ∀ j < p.k, (p.target j:ℤ) ≤ dot p.n x (p.r j)

def bump (i : ℕ) (j : ℕ) : ℤ := if j=i then 1 else 0
def inc (x : Vec) (i j : ℕ) := x j + bump i j
def dec (x : Vec) (i j : ℕ) := x j - bump i j

variable {n : ℕ} {x y f : Vec} {p : Problem} {i : ℕ}

lemma absSum {a : Vec} {c : ℤ} (hn : n ≤ 85) (hc : 0 ≤ c) (h : ∀ j < n, |a j| ≤ c) :
    |∑ j ∈ range n, a j| ≤ 85*c := by
  have he := (abs_sum_le_sum_abs a (range n)).trans
    (sum_le_card_nsmul _ _ c (fun j hj => h j (mem_range.mp hj)))
  rw [card_range,nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by omega) hc)

lemma absDot {a : Vec} {c : ℤ} (hn : n ≤ 85) (hc : 0 ≤ c) (hx : bits n x)
    (h : ∀ j < n, |a j| ≤ c) : |dot n x a| ≤ 85*c := by
  apply absSum hn hc
  intro j hj
  rcases hx j hj with e|e
  · simpa only [e,zero_mul,abs_zero] using hc
  simpa only [e,one_mul] using h j hj

lemma Valid.g (hp : Valid p) (hy : bits p.n y) (hi : i < p.n) :
    |p.gain y i| ≤ 86*M := by
  have h := absDot hp.size (by decide : 0 ≤ M) hy (hp.quad i hi)
  unfold Problem.gain
  rw [abs_le] at h ⊢
  have := abs_le.mp (hp.linear i hi)
  omega

lemma Valid.d (hp : Valid p) (hf : bits p.n f) (hy : bits p.n y) (hi : i < p.n) :
    |p.low f y i| ≤ C := by
  have h := absDot hp.size (by decide : 0 ≤ M) hf (a:=fun j => min (p.b i j) 0)
    (fun j hj => by have := abs_le.mp (hp.quad i hi j hj); rw [abs_le]; omega)
  have h1 := hp.g hy hi
  have h2 : 257*M ≤ C := by decide
  unfold Problem.low
  rw [abs_le] at h h1 ⊢
  omega

lemma Valid.bound (hp : Valid p) (hy : bits p.n y) : |p.score y| ≤ L := by
  refine (absDot hp.size (by decide : 0 ≤ C) hy (a:=fun i => 2*p.c i + dot p.n y (p.b i))
    ?_).trans (by decide)
  intro j hj
  have h := abs_le.mp (absDot hp.size (by decide : 0 ≤ M) hy (hp.quad j hj))
  have := abs_le.mp (hp.linear j hj)
  have h1 : 87*M ≤ C := by decide
  rw [abs_le]
  omega

lemma dot_ext {u v : Vec} (h : ∀ i < n, x i*y i = u i*v i) :
    dot n x y = dot n u v :=
  sum_congr rfl fun i hi => h i (mem_range.mp hi)

lemma dot_inc (hi : i < n) (x y : Vec) : dot n (inc x i) y = dot n x y + y i := by
  simp [dot,inc,bump,add_mul,sum_add_distrib,ite_mul,hi]

lemma dot_dec (hi : i < n) (x y : Vec) : dot n (dec x i) y = dot n x y - y i := by
  simp [dot,dec,bump,sub_mul,sum_sub_distrib,ite_mul,hi]

lemma gain_inc (hp : Valid p) (hi : i < p.n) (y : Vec) {j : ℕ} (hj : j < p.n) :
    p.gain (inc y i) j = p.gain y j + p.b i j := by
  rw [Problem.gain,dot_inc hi,Problem.gain,hp.symm j hj i hi,add_assoc]

lemma low_no (hp : Valid p) (hi : i < p.n) (f y : Vec) {j : ℕ} (hj : j < p.n) :
    p.low (dec f i) y j = p.low f y j + max (-(p.b i j)) 0 := by
  rw [Problem.low,dot_dec hi,Problem.low,hp.symm j hj i hi]
  omega

lemma low_yes (hp : Valid p) (hi : i < p.n) (f y : Vec) {j : ℕ} (hj : j < p.n) :
    p.low (dec f i) (inc y i) j = p.low f y j + max (-(p.b i j)) 0 + 2*p.b i j := by
  rw [Problem.low,dot_dec hi,Problem.low,hp.symm j hj i hi,gain_inc hp hi y hj]
  omega

lemma score_inc (hp : Valid p) (hi : i < p.n) (y : Vec) :
    p.score (inc y i) = p.score y + 2*p.gain y i := by
  rw [Problem.score,dot_inc hi,Problem.score,Problem.gain,dot_inc hi,hp.diag i hi]
  have he : dot p.n y (fun j => 2*p.c j + dot p.n (inc y i) (p.b j)) =
      dot p.n y (fun j => 2*p.c j + dot p.n y (p.b j)) + dot p.n y (p.b i) := by
    unfold dot
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have he := dot_inc hi y (p.b j)
    unfold dot at he
    dsimp only
    rw [he,hp.symm j (mem_range.mp hj) i hi]
    ring
  rw [he]
  ring

lemma score_expand (hp : Valid p) (x y : Vec) :
    p.score x = p.score y +
      dot p.n (fun i => x i-y i) (fun i => 2*p.gain y i + dot p.n (fun j => x j-y j) (p.b i)) := by
  have he : ∑ i ∈ range p.n, x i * dot p.n y (p.b i) =
      ∑ i ∈ range p.n, y i * dot p.n x (p.b i) := by
    simp only [dot,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hp.symm j (mem_range.mp hj) i (mem_range.mp hi)]
    ring
  have hh : ∑ i ∈ range p.n, (x i * dot p.n y (p.b i)- y i * dot p.n x (p.b i)) = 0 := by
    rw [sum_sub_distrib,he,sub_self]
  conv_rhs => rw [← sub_zero (p.score y + _),← hh]
  rw [Problem.score,Problem.score,dot,dot,dot,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have e : dot p.n (fun j => x j-y j) (p.b i) = dot p.n x (p.b i) - dot p.n y (p.b i) := by
    simp only [dot,sub_mul,sum_sub_distrib]
  rw [e,Problem.gain]
  ring
end DemandFour.Poly
