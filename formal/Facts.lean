import Sound
import Balance

/-! Reflection interface for the numerical input. The dimensions, masks,
objectives, rows, coordinates, weights and cancellation tests are checked
independently of the proof stream. -/
namespace DemandFour.Poly
open Finset
set_option maxHeartbeats 2400000

def fast : ℕ → Vec → ℤ
  | 0,_ => 0
  | n+1,f => fast n f + f n
lemma fast_eq (n : ℕ) (f : Vec) : fast n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [fast]
  | succ n ih => rw [fast,sum_range_succ,ih]

def packFast : ℕ → Vec → ℕ
  | 0,_ => 0
  | n+1,f => packFast n f + B^n * (f n).toNat
lemma pack_eq (n : ℕ) (f : Vec) : packFast n f = enc n f := by
  unfold enc
  induction n with
  | zero => simp [packFast]
  | succ n ih => rw [packFast,sum_range_succ,ih]

def digit (z i : ℕ) : ℕ := z/B^i%B

def instanceOf (m : Matrix) (s : State) : Problem where
  n := m.n
  c i := (digit s.g i:ℤ) - H
  b i j := (digit (m.row i) j:ℤ) - H
  q := m.q
  k := m.k
  r j i := digit (m.tests j).1 i
  target j := (m.tests j).2

def all (n : ℕ) (f : ℕ → Bool) := (List.range n).all f
lemma all_iff {n : ℕ} {f : ℕ → Bool} :
    all n f = true ↔ ∀ i < n, f i = true := by simp [all,List.all_eq_true]

def core (p : Problem) :=
  decide (p.n ≤ 85) && decide ((p.q:ℤ) ≤ M) &&
  all p.n (fun i => decide (|p.c i| ≤ M) && decide (p.b i i = 0) &&
    all p.n (fun j => decide (|p.b i j| ≤ M) && decide (p.b i j = p.b j i))) &&
  all p.k (fun j => all p.n (fun i => decide (0 ≤ p.r j i ∧ p.r j i ≤ 5)))

lemma core_ok {p : Problem} (h : core p = true) : Valid p := by
  simp only [core,Bool.and_eq_true,decide_eq_true_eq,all_iff] at h
  obtain ⟨⟨⟨hn,hq⟩,hm⟩,hr⟩ := h
  exact ⟨hn,hq,fun i hi => (hm i hi).1.1, fun i hi j hj => ((hm i hi).2 j hj).1,
    fun i hi j hj => ((hm i hi).2 j hj).2,fun i hi => (hm i hi).1.2,hr⟩

def input (m : Matrix) (s : State) : Bool :=
  let p := instanceOf m s
  m.rep == packFast m.n (fun _ => 1) &&
  all m.n (fun i => m.row i == packFast m.n (biased (p.b i)) &&
    m.neg i == packFast m.n (fun j => max (-p.b i j) 0)) &&
  all m.k (fun j => (m.tests j).1 == packFast m.n (p.r j))

lemma input_ok {m : Matrix} {s : State} (h : input m s = true) :
    Realizes m (instanceOf m s) := by
  simp only [input, Bool.and_eq_true,beq_iff_eq,all_iff,pack_eq] at h
  exact ⟨rfl,h.1.1,rfl,fun i hi => (h.1.2 i hi).1,fun i hi => (h.1.2 i hi).2,rfl,
    fun j hj => Prod.ext (h.2 j hj) rfl⟩

def initial (m : Matrix) (s : State) : Bool :=
  let p := instanceOf m s
  s.free == m.rep && s.yes == 0 && s.cost == H/2 &&
  s.g == packFast m.n (biased p.c) &&
  s.d == packFast m.n (fun i => (H:ℤ)+ (2*p.c i + fast m.n (fun j => min (p.b i j) 0)))

lemma initial_ok {m : Matrix} {s : State} (h : initial m s = true)
    (hm : Realizes m (instanceOf m s)) : s = start (instanceOf m s) := by
  simp only [initial,Bool.and_eq_true,beq_iff_eq,pack_eq,fast_eq] at h
  obtain ⟨⟨⟨⟨hf,hy⟩,hc⟩,hg⟩,hd⟩ := h
  have e : ∀ a : State, ∀ b : State, a.free=b.free → a.yes=b.yes → a.cost=b.cost →
      a.g=b.g → a.d=b.d → a=b := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
    simp
    exact fun a b c d e => ⟨a,b,c,d,e⟩
  refine e _ _ (hf.trans hm.unit) hy hc hg ?_
  rw [hd]
  apply enc_ext
  intro i _
  simp [biased,Problem.low,Problem.gain,dot,instanceOf]

def geometry (p : Problem) (t : ℕ) (s r : ℕ → Site) :=
  all p.n (fun i => decide (|(s i).1| ≤ 6 ∧ |(s i).2| ≤ 6) &&
    all p.n (fun j => decide (s i = s j → i = j))) &&
  all p.k (fun j =>
    all p.n (fun i => decide (p.r j i ≤ strength t (r j) (s i))) &&
    decide ((p.target j:ℤ) + fast t (fun i => 1+2*(i:ℤ)*(i+1)) ≤ 4+fast p.n (p.r j)))

lemma geometry_ok {p : Problem} {t : ℕ} {s r : ℕ → Site} (h : geometry p t s r = true) :
    (∀ i < p.n, small (s i)) ∧ ∃ P : Patch p t, P.site = s := by
  simp only [geometry,Bool.and_eq_true,decide_eq_true_eq,all_iff,fast_eq] at h
  refine ⟨fun i hi => (h.1 i hi).1,⟨s,r,fun i hi => (h.1 i hi).2,
    fun j hj => (h.2 j hj).1,fun j hj => (h.2 j hj).2⟩,rfl⟩

def moment (p : Problem) (s : ℕ → Site) : ℤ :=
  fast p.n (fun i => fast p.n (fun j =>
    if p.b i j = 0 then 0 else p.b i j * (↑(B^tag (s j-s i)):ℤ)))

lemma moment_eq (p : Problem) (s : ℕ → Site) : moment p s = eval p s := by
  simp only [moment,fast_eq,eval,Nat.cast_pow]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  · simp [*]
  rfl
end DemandFour.Poly
