import Encoding
namespace DemandFour.Poly
open Finset
set_option maxHeartbeats 2000000

variable {p : Problem} {m : Matrix} {x f y : Vec} {s : State}

lemma leaf_false (hp : Valid p) (hm : Realizes m p) (hs : Matches s p f y)
    (h : Node p x f y) (ha : p.sat x) (bad : p.score x < 2*(p.q:ℤ))
    (j : ℕ) (hl : leaf m s j = true) : False := by
  have he := shortage_eq hp hm hs h bad
  obtain ⟨h0,hg,hbound⟩ := restrict hp h bad
  have hn : shortage m s ≠ 0 := by omega
  simp only [leaf,beq_eq_false_iff_ne.mpr hn,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq,hm.len] at hl
  have hj := hl.1
  have hlt := hl.2
  let z := fun i => y i + if p.low f y i < gap p f y then f i else 0
  have hb : bits p.n z := by
    intro i hi
    have := h.free i hi
    have := h.yes i hi
    have := h.disjoint i hi
    unfold z
    split <;> omega
  have hd : good p.n (fun i => biased (p.low f y) i - (shortage m s:ℤ)*1) := by
    intro i hi
    have h1 := abs_le.mp (hp.d h.free h.yes hi)
    have := sizes
    simp only [biased]
    omega
  have hr : good p.n (p.r j) := by
    intro i hi
    have := hp.rows j hj i hi
    have := sizes
    omega
  have hz : s.yes+below s.free (s.d - shortage m s * m.rep) = enc p.n z := by
    rw [hs.yes,hs.free,hs.d,hm.unit,rep,enc_mul,
      enc_sub (fun i _ => by simp) (fun i hi => by exact sub_nonneg.mp (hd i hi).1),
      below_eq h.free hd, enc_add (fun i hi => (h.yes.ok i hi).1) (by
        intro i hi
        split
        · exact (h.free.ok i hi).1
        exact le_rfl)]
    apply enc_ext
    intro i hi
    unfold z biased
    rw [he]
    simp
    split_ifs <;> first | rfl | omega
  let v := fun i => p.r j i * z i
  have hv (i) (hi : i < p.n) : 0 ≤ v i ∧ v i ≤ 5 := by
    have := hp.rows j hj i hi
    unfold v
    rcases hb i hi with e|e <;> simp [e,this]
  have hv' := enc_sum (n:=p.n) (f:=v) (fun i hi => (hv i hi).1) (by
    have h1 := absSum hp.size (a:=v) (c:=5) (by decide)
      (fun i hi => by rw [abs_of_nonneg (hv i hi).1]; exact (hv i hi).2)
    exact lt_of_le_of_lt (le_trans (le_abs_self _) h1) (by decide))
  rw [hz,hm.tests j hj] at hlt
  simp only [keep_eq hr hb] at hlt
  have hh : (p.target j:ℤ) ≤ ∑ i ∈ range p.n, v i := by
    refine (ha j hj).trans ?_
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    unfold v
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hbound i hi) (hr i hi).1
  rw [← hv'] at hh
  exact hlt.not_ge (by exact_mod_cast hh)

theorem sound (hp : Valid p) (hm : Realizes m p)
    (ha : p.sat x) (proof : passed m s) (hs : Matches s p f y) (h : Node p x f y) :
    2*(p.q:ℤ) ≤ p.score x := by
  by_contra! bad
  obtain ⟨u,hu⟩ := proof
  induction u generalizing s f y with
  | stop j => exact leaf_false hp hm hs h ha bad j hu
  | fork i l r il ir =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,hm.size] at hu
    obtain ⟨⟨⟨hi,hf⟩,hy⟩,hn⟩ := hu
    rw [hs.free,enc_digit h.free.ok hi] at hf
    have e : f i = 1 := by omega
    rcases h.step hi e with h'|h'
    · exact ir (match_no hp hm hs h.free h.yes hi e) h' hn
    · exact il (match_yes hp hm hs h.free h.yes h'.free h'.yes hi e) h' hy

def start (p : Problem) : State :=
  ⟨rep p.n,0,H/2,enc p.n (biased p.c),
    enc p.n (biased (p.low (fun _ => 1) (fun _ => 0)))⟩

theorem certified (hp : Valid p) (hm : Realizes m p) (ha : p.sat x)
    (hx : bits p.n x) (proof : passed m (start p)) : 2*(p.q:ℤ) ≤ p.score x := by
  have hs : Matches (start p) p (fun _ => 1) (fun _ => 0) := by
    refine ⟨rfl,by simp [start,enc],?_,?_,rfl⟩
    · have he : (2:ℤ)*(↑(H/2:ℕ):ℤ) = H := by decide +kernel
      simpa [start,Problem.score,dot] using he
    · apply enc_ext
      intro i _
      simp [Problem.gain,dot,biased]
  refine sound hp hm ha proof hs ⟨hx,?_,?_,?_,?_,?_⟩
  all_goals intro i hi; have := hx i hi; try dsimp only
  all_goals omega
#print axioms certified
end DemandFour.Poly
