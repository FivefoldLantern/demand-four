import Bound
import ProofTree

namespace DemandFour.Poly
open Finset
set_option maxHeartbeats 3000000

def biased (f : Vec) (i : ℕ) := (H:ℤ)+f i
def rep (n : ℕ) := enc n (fun _ => 1)

structure Realizes (m : Matrix) (p : Problem) : Prop where
  size : m.n = p.n
  unit : m.rep = rep p.n
  target : m.q = p.q
  rows : ∀ i < p.n, m.row i = enc p.n (biased (p.b i))
  neg : ∀ i < p.n, m.neg i = enc p.n (fun j => max (-p.b i j) 0)
  len : m.k = p.k
  tests : ∀ j < p.k, m.tests j = (enc p.n (p.r j),p.target j)

structure Matches (s : State) (p : Problem) (f y : Vec) : Prop where
  free : s.free = enc p.n f
  yes : s.yes = enc p.n y
  value : 2*(s.cost:ℤ) = H+p.score y
  g : s.g = enc p.n (biased (p.gain y))
  d : s.d = enc p.n (biased (p.low f y))

variable {p : Problem} {m : Matrix} {x f y : Vec} {s : State} {i : ℕ}

lemma sizes : 0 ≤ M ∧ 86*M ≤ C ∧ C ≤ L ∧ 5*L < H ∧ (B:ℤ)=2*H ∧ 5 ≤ M := by decide

lemma gain_good (hp : Valid p) (hy : bits p.n y) : good p.n (biased (p.gain y)) := by
  intro j hj
  have he := abs_le.mp (hp.g hy hj)
  have := sizes
  unfold biased
  omega

lemma low_good (hp : Valid p) (hf : bits p.n f) (hy : bits p.n y) :
    good p.n (biased (p.low f y)) := by
  intro j hj
  have he := abs_le.mp (hp.d hf hy hj)
  have := sizes
  unfold biased
  omega

lemma row_good (hp : Valid p) (hi : i < p.n) : good p.n (biased (p.b i)) := by
  intro j hj
  have he := abs_le.mp (hp.quad i hi j hj)
  have := sizes
  unfold biased
  omega

lemma dec_enc (hf : bits p.n f) (hi : i < p.n) (he : f i = 1) :
    enc p.n f - B^i = enc p.n (dec f i) := by
  rw [enc_one hi]
  apply enc_sub
  · intro j _
    split <;> omega
  intro j hj
  have := hf j hj
  split <;> subst_vars <;> omega

lemma neg_low (hp : Valid p) (hm : Realizes m p) (hs : Matches s p f y)
    (hf : bits p.n f) (hy : bits p.n y) (hi : i < p.n) :
    s.d + m.neg i = enc p.n (biased (p.low (dec f i) y)) := by
  rw [hs.d,hm.neg i hi,enc_add (fun j hj => (low_good hp hf hy j hj).1)
    (fun _ _ => le_max_right _ _)]
  apply enc_ext
  intro j hj
  rw [biased,biased,low_no hp hi f y hj,add_assoc]

lemma match_no (hp : Valid p) (hm : Realizes m p) (hs : Matches s p f y)
    (hf : bits p.n f) (hy : bits p.n y) (hi : i < p.n) (he : f i = 1) :
    Matches (takeNo m s i) p (dec f i) y :=
  ⟨by rw [takeNo]; simp only [hs.free,dec_enc (p:=p) hf hi he], hs.yes, hs.value, hs.g,
   neg_low hp hm hs hf hy hi⟩

lemma match_yes (hp : Valid p) (hm : Realizes m p) (hs : Matches s p f y)
    (hf : bits p.n f) (hy : bits p.n y) (hf' : bits p.n (dec f i))
    (hy' : bits p.n (inc y i)) (hi : i < p.n) (he : f i = 1) :
    Matches (takeYes m s i) p (dec f i) (inc y i) := by
  have hr := row_good hp hi
  have hg := gain_good hp hy
  have hg' := gain_good hp hy'
  have hd := low_good hp hf' hy
  have hd' := low_good hp hf' hy'
  constructor
  · simp only [takeYes,hs.free,dec_enc (p:=p) hf hi he]
  · simp only [takeYes,hs.yes,enc_one hi]
    apply enc_add (fun j hj => (hy.ok j hj).1)
    intro j _
    split <;> omega
  · simp only [takeYes,hs.g,enc_digit hg hi,score_inc hp hi y]
    have := sizes
    have hv := hs.value
    have hyb := abs_le.mp (hp.bound hy')
    rw [score_inc hp hi y] at hyb
    have h0 := (hg i hi).1
    unfold biased at *
    omega
  · simp only [takeYes,hs.g,hm.rows i hi,hm.unit,rep]
    rw [enc_add (fun j hj => (hg j hj).1) (fun j hj => (hr j hj).1),enc_mul,
      enc_sub (fun j _ => by simp) (by
        intro j hj
        have he := (hg' j hj).1
        simp only [biased,gain_inc hp hi y hj] at he ⊢
        omega)]
    apply enc_ext
    intro j hj
    simp only [biased,gain_inc hp hi y hj]
    ring
  · simp only [takeYes,neg_low hp hm hs hf hy hi,hm.rows i hi,hm.unit,rep]
    rw [enc_mul,enc_mul,enc_add (fun j hj => (hd j hj).1) (fun j hj =>
      mul_nonneg (Int.natCast_nonneg _) (hr j hj).1),enc_sub (fun j _ => by simp) (by
        intro j hj
        have he := (hd' j hj).1
        have hb := sizes
        simp only [biased,low_yes hp hi f y hj,low_no hp hi f y hj] at he ⊢
        push_cast
        omega)]
    apply enc_ext
    intro j hj
    simp only [biased,low_yes hp hi f y hj,low_no hp hi f y hj]
    rw [sizes.2.2.2.2.1]
    push_cast
    ring

lemma shortage_eq (hp : Valid p) (hm : Realizes m p) (hs : Matches s p f y)
    (h : Node p x f y) (bad : p.score x < 2*(p.q:ℤ)) :
    (shortage m s:ℤ) = gap p f y := by
  let mask := fun i => if p.low f y i < 0 then f i else 0
  have hb : bits p.n mask := by
    intro j hj
    unfold mask
    split
    · exact h.free j hj
    exact Or.inl rfl
  have hd := low_good hp h.free h.yes
  have he : below s.free s.d = enc p.n mask := by
    rw [hs.free,hs.d,below_eq h.free hd]
    apply enc_ext
    intro j _
    simp [mask,biased]
  have hz : H*enc p.n mask - keep s.d (enc p.n mask) = enc p.n (loss p f y) := by
    rw [hs.d,keep_eq hd hb,enc_mul,enc_sub (fun j hj =>
      mul_nonneg (hd j hj).1 (hb.ok j hj).1) (by
        intro j hj
        have := h.free j hj
        unfold mask biased
        split <;> rcases this with e|e <;> simp [e]; omega)]
    apply enc_ext
    intro j hj
    simp only [loss,mask,biased]
    rcases h.free j hj with e|e <;> rw [e] <;> split <;> simp <;> omega
  have hsum := enc_sum (n:=p.n) (f:=loss p f y)
    (fun j hj => mul_nonneg (h.free.ok j hj).1 (le_max_right _ _)) (by
      have := (loss_bound hp h).2
      have := sizes
      omega)
  have hg := (restrict hp h bad).1
  have hv := hs.value
  unfold gap at *
  simp only [shortage,he,hz,hm.target]
  omega

end DemandFour.Poly
