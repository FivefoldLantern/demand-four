import OrbitCheck
import Charge

namespace DemandFour.Poly.Table
open Finset

/-- The exact inequalities with every tower outside the patch switched on. -/
def localInput (p : Problem) (s : ℕ → Site) (t : ℕ) (x : Vec) :=
  ∀ i < p.n, localRow p s t i ≤ dot p.n x (fun j => strength t (s i) (s j))

def polynomialLemma (p : Problem) (s : ℕ → Site) (t h a b : ℕ) :=
  (range p.n).image s = diamond 0 (t-1+h) ∧ 0 < p.q ∧
  (p.q:ℤ)*a = (∑ i ∈ range p.n, p.c i)*b ∧
  (∀ k < 625, coeff p s k = 0) ∧
  (∀ x : Vec, bits p.n x → localInput p s t x → 2*(p.q:ℤ) ≤ p.score x)

theorem establish {m : Matrix} {u : State} {t h a b : ℕ} {s r : ℕ → Site}
    (hc : core (instanceOf m u) = true)
    (hi : input m u = true) (h0 : initial m u = true)
    (hg : geometry (instanceOf m u) t s r = true)
    (hm : moment (instanceOf m u) s = 0)
    (hq : 0 < (instanceOf m u).q) (htree : passed m u)
    (hr : ((instanceOf m u).q:ℤ)*a = fast (instanceOf m u).n (instanceOf m u).c * b)
    (hl : localChecks (instanceOf m u) s r t h = true) :
    polynomialLemma (instanceOf m u) s t h a b := by
  let p := instanceOf m u
  have hp := core_ok hc
  have hmi := input_ok hi
  have hw : passed m (start p) := by
    have he : u = start p := initial_ok h0 hmi
    exact he ▸ htree
  rw [moment_eq] at hm
  rw [fast_eq] at hr
  refine ⟨?_,hq,hr,coeff_zero hp (geometry_ok hg).1 hm,?_⟩
  · simp only [localChecks,Bool.and_eq_true,beq_iff_eq,all_iff,decide_eq_true_eq] at hl
    have hsize : p.n = 1 + 2*(t-1+h)*(t-1+h+1) := hl.1.1.1
    have hs : ∀ i < p.n, index (s i) = i ∧ man (s i) 0 ≤ ↑(t-1+h) := hl.1.1.2
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact diamond_mem.mpr (hs i (mem_range.mp hi)).2
    · have hinj : Set.InjOn s (range p.n) := by
        intro i hi j hj he
        exact (hs i (mem_range.mp hi)).1.symm.trans
          ((congrArg index he).trans (hs j (mem_range.mp hj)).1)
      rw [card_image_of_injOn hinj,card_range,hsize]
      exact diamond_card _ _
  · intro x hx hlocal
    apply certified hp hmi _ hx hw
    intro j hj
    simp only [localChecks,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,all_iff] at hl
    have hh := hl.2 j hj
    have hu := hlocal _ hh.1.1.1
    rw [← hh.1.2,hh.1.1.2] at hu
    exact hu.trans_eq (dot_ext fun i hi => by rw [hh.2 i hi])

end DemandFour.Poly.Table
