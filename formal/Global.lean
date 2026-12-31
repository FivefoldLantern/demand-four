import Facts

/-! Pair terms with the same displacement have the same translated mean. -/
namespace DemandFour.Poly
open Finset Filter
open scoped Classical
set_option maxHeartbeats 3000000

variable {T : Set Site} {p : Problem} {t : ℕ} {W : Window} {d : ℝ}

lemma pair_means (W : Window) (T : Set Site) :
    ∃ g : Site → ℝ, ∀ x y : Site, Has W (fun v => ind T (v+x) * ind T (v+y)) (g (y-x)) := by
  let A := fun z : Site => {v | v ∈ T ∧ v+z ∈ T}
  choose g hg using fun z => indHas W (A z)
  refine ⟨g,fun x y => ((hg (y-x)).translate x).congr ?_⟩
  intro v
  simp [ind,A,show v+x+(y-x) = v+y by abel]
  split_ifs <;> simp_all

lemma global_mean (hp : Valid p) (P : Patch p t) (hs : ∀ i < p.n, small (P.site i))
    (he : eval p P.site = 0) (h : Has W (ind T) d) :
    Has W (fun v => p.score (assignment P T v)) ((2:ℝ)*((fast p.n p.c):ℝ)*d) := by
  obtain ⟨g,hg⟩ := pair_means W T
  let F := fun (i : ℕ) (v : Site) =>
    (2*p.c i)*ind T (v+P.site i) +
    ∑ j ∈ range p.n, p.b i j * (ind T (v+P.site i)*ind T (v+P.site j))
  let X := fun (i : ℕ) =>
    (2*(p.c i:ℝ))*d + ∑ j ∈ range p.n, (p.b i j:ℝ)*g (P.site j-P.site i)
  have hh (i : ℕ) : Has W (F i) (X i) := by
    have hu := ((h.translate (P.site i)).scale (2*p.c i))
    push_cast at hu
    exact hu.add (hasSum (F:=fun j v => p.b i j * (ind T (v+P.site i)*ind T (v+P.site j)))
      (X:=fun j => (p.b i j:ℝ)*g (P.site j-P.site i))
      (fun j _ => (hg (P.site i) (P.site j)).scale (p.b i j)))
  have hsum := hasSum (s:=range p.n) (F:=F) (X:=X) (fun i _ => hh i)
  have heq : ∑ i ∈ range p.n, X i = (2:ℝ)*((fast p.n p.c):ℝ)*d := by
    unfold X
    rw [sum_add_distrib,cancel hp hs he,add_zero,fast_eq,Int.cast_sum,mul_sum,sum_mul]
  rw [heq] at hsum
  refine hsum.congr ?_
  intro v
  unfold Problem.score dot
  apply sum_congr rfl
  intro i _
  simp only [F,assignment,mul_add,mul_sum]
  congr 1
  · ring
  apply sum_congr rfl
  intro j _
  ring

lemma lower {m : Matrix} {s : State} (hc : core (instanceOf m s) = true)
    (hi : input m s = true) (h0 : initial m s = true)
    {site recv : ℕ → Site} (hgeo : geometry (instanceOf m s) t site recv = true)
    (hm : moment (instanceOf m s) site = 0)
    (hq : 0 < (instanceOf m s).q) (htree : passed m s)
    {a b : ℤ} (hb : 0 < b)
    (hr : ((instanceOf m s).q:ℤ)*b = fast (instanceOf m s).n (instanceOf m s).c * a)
    (hf : Broadcast T t 4) :
    (a:ℝ)/b ≤ liminf (ratio T) atTop := by
  let p := instanceOf m s
  have hp := core_ok hc
  have hmi := input_ok hi
  obtain ⟨hs,P,he⟩ := geometry_ok hgeo
  subst site
  rw [moment_eq] at hm
  have hw : passed m (start p) := by
    have he' : s = start p := initial_ok h0 hmi
    exact he' ▸ htree
  obtain ⟨W,h⟩ := lowerWindow T
  have hle := (hasConst W (2*(p.q:ℤ))).mono (global_mean hp P hs hm h)
    (fun v => certified hp hmi (satisfies P hf v) (binary P T v) hw)
  push_cast at hle
  have hw' : 0 ≤ liminf (ratio T) atTop := by
    simpa using (hasConst W 0).mono h (fun v => (ind_le T v).1)
  have hq' : 0 < (p.q:ℝ) := by exact_mod_cast hq
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have heq : (p.q:ℝ)*(b:ℝ) = (fast p.n p.c:ℝ)*(a:ℝ) := by exact_mod_cast hr
  change 2*(p.q:ℝ) ≤ 2*(fast p.n p.c:ℝ)*liminf (ratio T) atTop at hle
  have hpos : 0 < (fast p.n p.c:ℝ) := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hw']
  rw [div_le_iff₀ hb',← mul_le_mul_iff_right₀ hpos,← heq]
  linarith only [mul_le_mul_of_nonneg_right hle hb'.le]
#print axioms lower
end DemandFour.Poly
