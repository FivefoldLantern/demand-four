import Lattice

/-! A packed vector of bounded signals with a digitwise threshold test. -/
namespace DemandFour.Tips
open Finset
set_option maxHeartbeats 1600000

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 128 * pack n (fun i => f (i+1))

def ones (n : ℕ) := pack n (fun _ => 1)

lemma pack_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega),ih (g:=fun i => g (i+1)) (fun i hi => h _ (by omega))]

lemma pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n (fun i => f i+g i) = pack n f + pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,pack,ih (fun i => f (i+1)) (fun i => g (i+1))]
    omega

def marks (n s : ℕ) := ((s+59*ones n)/64 &&& ones n)

lemma marks_succ {a : ℕ} (ha : a < 69) (n s : ℕ) :
    marks (n+1) (a+128*s) = (if 4 < a then 1 else 0) + 128*marks n s := by
  have hr : ones (n+1) = 1+128*ones n := rfl
  have hd : ((a+128*s+59*ones (n+1))/64)/128 = (s+59*ones n)/64 := by rw [hr]; omega
  have h1 : marks (n+1) (a+128*s) / 128 = marks n s := by
    unfold marks
    rw [show 128 = (2:ℕ)^7 by decide, Nat.and_div_two_pow,
      show (2:ℕ)^7 = 128 by decide, hd, hr, show (1+128*ones n)/128 = ones n by omega]
  have h2 : marks (n+1) (a+128*s) % 128 = if 4 < a then 1 else 0 := by
    unfold marks
    rw [show 128 = (2:ℕ)^7 by decide, Nat.and_mod_two_pow,
      show (2:ℕ)^7 = 128 by decide, hr, show (1+128*ones n)%128 = 1 by omega, Nat.and_one_is_mod]
    split <;> omega
  omega

lemma marks_sum {n : ℕ} {f : ℕ → ℕ} (hn : n ≤ 25) (hf : ∀ i < n, f i < 69) :
    marks n (pack n f) % 127 = ∑ i ∈ range n, if 4 < f i then 1 else 0 := by
  induction n generalizing f with
  | zero => simp [marks,ones,pack]
  | succ n ih =>
    rw [pack,marks_succ (hf 0 (by omega)), sum_range_succ']
    have he := ih (f:=fun i => f (i+1)) (by omega) (fun i hi => hf _ (by omega))
    have hh := sum_le_card_nsmul (range n) (fun i => if 4 < f (i+1) then 1 else 0) (1:ℕ)
      (fun i _ => by split <;> omega)
    simp only [card_range,smul_eq_mul,mul_one] at hh
    split <;> omega

lemma pack_digit {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 128)
    {i : ℕ} (hi : i < n) : pack n f / 128^i % 128 = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack]
    have h := hf 0 (by omega)
    cases i with
    | zero => rw [pow_zero,Nat.div_one]; omega
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,show (f 0+128*pack n (fun i => f (i+1)))/128 =
        pack n (fun i => f (i+1)) by omega]
      exact ih (f:=fun i => f (i+1)) (fun i hi => hf _ (by omega)) (by omega)

end DemandFour.Tips
