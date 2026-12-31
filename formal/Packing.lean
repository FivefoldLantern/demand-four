import Engine
import Lattice

/-! Arithmetic of base 2^128 digits. The evaluator only uses nonnegative
packed words. Signed coefficients are stored with a half-base bias. -/
namespace DemandFour.Poly
open Finset
set_option maxHeartbeats 2000000

abbrev Vec := ℕ → ℤ
def enc (n : ℕ) (f : Vec) : ℕ := ∑ i ∈ range n, B^i * (f i).toNat
def good (n : ℕ) (f : Vec) := ∀ i < n, 0 ≤ f i ∧ f i < B
def bits (n : ℕ) (f : Vec) := ∀ i < n, f i = 0 ∨ f i = 1

variable {n : ℕ} {f g : Vec}

lemma enc_ext (h : ∀ i < n, f i = g i) : enc n f = enc n g := by
  unfold enc
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

lemma enc_succ (n : ℕ) (f : Vec) :
    enc (n+1) f = (f 0).toNat + B*enc n (fun i => f (i+1)) := by
  rw [enc,sum_range_succ',enc,mul_sum,add_comm]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc]

lemma enc_add (hf : ∀ i < n, 0 ≤ f i) (hg : ∀ i < n, 0 ≤ g i) :
    enc n f + enc n g = enc n (fun i => f i+g i) := by
  rw [enc,enc,enc,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← mul_add,Int.toNat_add (hf i (mem_range.mp hi)) (hg i (mem_range.mp hi))]

lemma enc_sub (hg : ∀ i < n, 0 ≤ g i) (h : ∀ i < n, g i ≤ f i) :
    enc n f - enc n g = enc n (fun i => f i-g i) := by
  have e := enc_add (f:=fun i => f i-g i) (fun i hi => sub_nonneg.mpr (h i hi)) hg
  simp only [sub_add_cancel] at e
  rw [← e,Nat.add_sub_cancel]

lemma enc_mul (c n : ℕ) (f : Vec) :
    c*enc n f = enc n (fun i => c*f i) := by
  rw [enc,enc,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : 0 ≤ f i
  · rw [Int.toNat_mul (Int.natCast_nonneg _) h,Int.toNat_natCast,mul_left_comm]
  rw [Int.toNat_of_nonpos (by omega : f i ≤ 0),Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (Int.natCast_nonneg _) (by omega : f i ≤ 0)),mul_zero,mul_zero]

lemma enc_one {i : ℕ} (hi : i < n) : B^i = enc n (fun j => if j = i then 1 else 0) := by
  simp [enc,apply_ite Int.toNat,hi]

lemma bits.ok (h : bits n f) : good n f := by
  intro i hi
  rcases h i hi with e|e <;> rw [e] <;> decide

lemma good.tail (h : good (n+1) f) : good n (fun i => f (i+1)) :=
  fun i hi => h _ (by omega)

lemma enc_digit (h : good n f) {i : ℕ} (hi : i < n) :
    enc n f / B^i % B = (f i).toNat := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [enc_succ]
    have e : (f 0).toNat < B := by have := h 0 (by omega); omega
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < B),
        Nat.div_eq_of_lt e,zero_add]
      exact ih h.tail (by omega)

lemma enc_small (h : good n f) : enc n f < B^n := by
  induction n generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    have e : (f 0).toNat < B := by have := h 0 (by omega); omega
    rw [enc_succ,pow_succ']
    have hh := Nat.mul_le_mul_left B (ih h.tail)
    rw [Nat.mul_succ] at hh
    omega

lemma ext_digit {a b : ℕ} (ha : a < B^n) (hb : b < B^n)
    (h : ∀ i < n, a / B^i % B = b / B^i % B) : a = b := by
  induction n generalizing a b with
  | zero => rw [pow_zero] at ha hb; omega
  | succ n ih =>
    have e := h 0 (by omega)
    simp only [pow_zero,Nat.div_one] at e
    have hh : a/B = b/B := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < B),← pow_succ]; exact ha
      · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < B),← pow_succ]; exact hb
      intro i hi
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_succ']
      exact h _ (by omega)
    have he := Nat.mod_add_div a B
    rw [e,hh,Nat.mod_add_div] at he
    exact he.symm

lemma and_digit (a b i : ℕ) :
    (a &&& b) / B^i % B = (a/B^i%B) &&& (b/B^i%B) := by
  unfold B
  rw [← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

lemma mask_digit (c : ℕ) (hc : c < B) : c &&& (B-1) = c := by
  rw [B,Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hc

lemma keep_eq (hf : good n f) (hg : bits n g) :
    keep (enc n f) (enc n g) = enc n (fun i => f i * g i) := by
  have hb : good n (fun i => ((B-1:ℕ):ℤ)*g i) := by
    intro i hi
    dsimp only
    rcases hg i hi with e|e <;> rw [e] <;> decide
  have hc : good n (fun i => f i*g i) := by
    intro i hi
    dsimp only
    rcases hg i hi with e|e
    · rw [e,mul_zero]; decide
    · rw [e,mul_one]; exact hf i hi
  rw [keep,enc_mul]
  apply ext_digit (lt_of_le_of_lt Nat.and_le_left (enc_small hf)) (enc_small hc)
  intro i hi
  rw [and_digit,enc_digit hf hi,enc_digit hb hi,enc_digit hc hi]
  rcases hg i hi with e|e
  · simp [e]
  · rw [e,mul_one,mul_one,Int.toNat_natCast]
    apply mask_digit
    have := hf i hi
    omega

lemma below_eq (hf : bits n f) (hg : good n g) :
    below (enc n f) (enc n g) = enc n (fun i => if g i < H then f i else 0) := by
  let r := fun i => if g i < H then 0 else f i
  have hr : bits n r := by intro i hi; unfold r; split; exact Or.inl rfl; exact hf i hi
  have he : enc n f &&& (enc n g / H) = enc n r := by
    apply ext_digit (lt_of_le_of_lt Nat.and_le_left (enc_small hf.ok)) (enc_small hr.ok)
    intro i hi
    rw [and_digit,enc_digit hf.ok hi,enc_digit hr.ok hi]
    unfold r
    rcases hf i hi with e|e
    · simp [e]
    rw [e,Int.toNat_one,Nat.one_and_eq_mod_two]
    have hd := enc_digit hg hi
    rw [Nat.div_div_eq_div_mul,mul_comm H]
    have hx := hg i hi
    rw [← Nat.div_div_eq_div_mul]
    unfold B H at *
    norm_num at *
    split <;> simp <;> omega
  rw [below,he,enc_sub (fun i hi => (hr.ok i hi).1) (by
    intro i hi
    unfold r
    split
    · exact (hf.ok i hi).1
    exact le_rfl)]
  apply enc_ext
  intro i _
  unfold r
  split <;> simp

lemma enc_sum (hf : ∀ i < n, 0 ≤ f i) (h : ∑ i ∈ range n, f i < (B:ℤ)-1) :
    (↑(enc n f % (B-1)) : ℤ) = ∑ i ∈ range n, f i := by
  have he : enc n f % (B-1) = (∑ i ∈ range n, (f i).toNat) % (B-1) := by
    unfold enc
    induction range n using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,Nat.add_mod,Nat.add_mod (f i).toNat,ih,Nat.mul_mod,
        Nat.pow_mod,show B%(B-1) = 1 by decide, one_pow, Nat.mod_eq_of_lt (by decide : 1 < B-1),
        one_mul,Nat.mod_mod]
  have hd : (↑(∑ i ∈ range n, (f i).toNat) : ℤ) = ∑ i ∈ range n, f i := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i hi => Int.toNat_of_nonneg (hf i (mem_range.mp hi))
  rw [he,Nat.mod_eq_of_lt (by omega),hd]
end DemandFour.Poly
