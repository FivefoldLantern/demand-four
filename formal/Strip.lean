import Periods
import IntegerTable3
import IntegerTable4
import IntegerTable5
/-! The polynomial boundary estimate. Close a finite square periodically
without adding towers. The local inequality holds unchanged in its core.
On the outer six layers use the uniform bound on the absolute score. -/
namespace DemandFour.Poly
open Finset Cell Tips
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
variable {p : Problem} {T : Set Site} {t : ℕ} {m : ℤ}

lemma cancel_int (hp : Valid p) {s : ℕ → Site} (hs : ∀ i < p.n, small (s i))
    (he : eval p s = 0) (g : Site → ℤ) :
    ∑ i ∈ range p.n, ∑ j ∈ range p.n, p.b i j * g (s j-s i) = 0 := by
  have h := cancel hp hs he (fun v => (g v:ℝ))
  exact_mod_cast h

lemma cell_score (hp : Valid p) (P : Patch p t) (hs : ∀ i < p.n, small (P.site i))
    (he : eval p P.site = 0) (hm : 0 < m) (hr : repeats m (ind T)) (b : ℤ) :
    ∑ v ∈ square b m, p.score (assignment P T v) =
      2*fast p.n p.c * (∑ v ∈ square b m, ind T v) := by
  let g := fun u => ∑ v ∈ square b m, ind T v * ind T (v+u)
  have pairs (i j : ℕ) :
      ∑ v ∈ square b m, ind T (v+P.site i) * ind T (v+P.site j) = g (P.site j-P.site i) := by
    let f := fun v => ind T v * ind T (v+(P.site j-P.site i))
    have hf : repeats m f := by
      intro x y v
      unfold f
      rw [hr x y v,add_right_comm,hr x y _]
    have hh := translated hm hf b (P.site i)
    simp only [f,show ∀ v : Site, v+P.site i+(P.site j-P.site i) = v+P.site j by
      intro v;abel] at hh
    exact hh
  let F := fun (i : ℕ) (v : Site) =>
    (2*p.c i)*ind T (v+P.site i) +
    ∑ j ∈ range p.n, p.b i j * (ind T (v+P.site i)*ind T (v+P.site j))
  have hrow (v : Site) : p.score (assignment P T v) = ∑ i ∈ range p.n, F i v := by
    unfold Problem.score dot
    apply sum_congr rfl
    intro i _
    simp only [F,assignment,mul_add,mul_sum]
    congr 1
    · ring
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [hrow]
  rw [sum_comm]
  have hterm (i : ℕ) :
      ∑ v ∈ square b m, F i v =
        2*p.c i*(∑ v ∈ square b m, ind T v) +
        ∑ j ∈ range p.n, p.b i j * g (P.site j-P.site i) := by
    unfold F
    rw [sum_add_distrib,← mul_sum,translated hm hr,sum_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← mul_sum,pairs]
  simp_rw [hterm]
  rw [sum_add_distrib,cancel_int hp hs he,add_zero,← sum_mul,← mul_sum,fast_eq]

def stripLaw (p : Problem) (t : ℕ) :=
  ∀ T, Broadcast T t 4 → ∀ n : ℕ, 6 ≤ n →
    (p.q:ℤ)*(2*(n:ℤ)+1)^2 ≤ fast p.n p.c * ((live T n).card:ℤ) +
      12*(2*p.q+L)*(2*(n:ℤ)+1)

theorem strip_estimate {mat : Matrix} {s : State} {site recv : ℕ → Site}
    (hc : core (instanceOf mat s) = true)
    (hi : input mat s = true) (h0 : initial mat s = true)
    (hg : geometry (instanceOf mat s) t site recv = true)
    (hm : moment (instanceOf mat s) site = 0) (htree : passed mat s) :
    stripLaw (instanceOf mat s) t := by
  let p := instanceOf mat s
  have hp := core_ok hc
  have hmi := input_ok hi
  obtain ⟨hs,P,he⟩ := geometry_ok hg
  subst site
  rw [moment_eq] at hm
  have hw : passed mat (start p) := by
    have h : s = start p := initial_ok h0 hmi
    exact h ▸ htree
  intro T ht n hn
  let b : ℤ := -(n:ℤ)
  let m : ℤ := 2*n+1
  let U := {v | wrap b m v ∈ T}
  have hU (v : Site) : ind U v = ind T (wrap b m v) := by
    by_cases h : wrap b m v ∈ T <;> simp [ind,U,h]
  have hr : repeats m (ind U) := by
    intro i j v
    rw [hU,hU]
    simp only [wrap,Prod.fst_add,Prod.snd_add,show v.1+i*m-b=v.1-b+i*m by ring,
      show v.2+j*m-b=v.2-b+j*m by ring,Int.add_mul_emod_self_right]
  have hu (v : Site) (hv : v ∈ box n) : ind U v = ind T v := by
    rw [box_eq] at hv
    rw [hU,fixed hv]
  have he := cell_score hp P hs hm (show 0 < m by unfold m;omega) hr b
  have hbox : square b m = box n := (box_eq n).symm
  rw [hbox,sum_congr (s₁:=box n) (f:=ind U) rfl hu] at he
  have hsum : ∑ v ∈ box n, ind T v = (live T n).card := by simp [live,ind]
  rw [hsum] at he
  let inner := box (n-6)
  have hsub : inner ⊆ box n := by
    intro v hv
    unfold inner at hv
    rw [in_box] at hv ⊢;omega
  have hcore (v : Site) (hv : v ∈ inner) : 2*(p.q:ℤ) ≤ p.score (assignment P U v) := by
    have eq : ∀ i < p.n, assignment P U v i = assignment P T v i := by
      intro i hi
      apply hu
      unfold inner at hv
      have hi' := hs i hi
      rw [in_box] at hv ⊢
      simp only [Prod.fst_add,Prod.snd_add]
      simp only [small,abs_le] at hi'
      omega
    have ha : p.sat (assignment P U v) := by
      intro j hj
      apply le_trans (satisfies P ht v j hj)
      exact le_of_eq (dot_ext fun i hi => by rw [eq i hi])
    exact certified hp hmi ha (binary P U v) hw
  have hout (v : Site) (_ : v ∈ box n \ inner) :
      -L ≤ p.score (assignment P U v) := (abs_le.mp (hp.bound (binary P U v))).1
  have ha := add_le_add (sum_le_sum hout) (sum_le_sum hcore)
  rw [sum_sdiff hsub,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),he] at ha
  unfold inner at ha
  rw [box_card,box_card,Nat.cast_pow,Nat.cast_pow] at ha
  simp only [Nat.cast_sub hn,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at ha
  change (p.q:ℤ)*(2*(n:ℤ)+1)^2 ≤ fast p.n p.c * ((live T n).card:ℤ) +
    12*(2*p.q+L)*(2*(n:ℤ)+1)
  have hL : 0 ≤ L := by decide +kernel
  linarith only [ha,hL,Int.natCast_nonneg p.q]

theorem all_strips : stripLaw T3.problem 3 ∧ stripLaw T4.problem 4 ∧ stripLaw T5.problem 5 :=
  ⟨strip_estimate T3.hCore T3.hInput T3.hStart T3.hGeom T3.hMoment T3.valid,
   strip_estimate T4.hCore T4.hInput T4.hStart T4.hGeom T4.hMoment T4.valid,
   strip_estimate T5.hCore T5.hInput T5.hStart T5.hGeom T5.hMoment T5.valid⟩
#print axioms all_strips
end
end DemandFour.Poly
