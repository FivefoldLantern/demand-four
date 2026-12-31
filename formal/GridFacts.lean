import Support
namespace DemandFour
open Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

def shellPoint (p : Site) (r : ℕ) (u : ℕ × ℕ) : Site :=
  let i : ℤ := u.2
  let j : ℤ := (r:ℤ) - i
  if u.1 = 0 then (p.1+i,p.2+j)
  else if u.1 = 1 then (p.1+j,p.2-i)
  else if u.1 = 2 then (p.1-i,p.2-j)
  else (p.1-j,p.2+i)

lemma shell_eq (p : Site) {r : ℕ} {u : ℕ × ℕ} (hu : u ∈ range 4 ×ˢ range r) :
    man (shellPoint p r u) p = r := by
  simp only [mem_product,mem_range] at hu
  unfold man shellPoint
  split_ifs <;> simp only [abs_eq_max_neg] <;> omega

lemma shell_unique (p : Site) {r : ℕ} :
    Set.InjOn (shellPoint p r) (↑(range 4 ×ˢ range r : Finset (ℕ × ℕ))) := by
  intro u hu v hv h
  simp only [mem_coe,mem_product,mem_range] at hu hv
  unfold shellPoint at h
  apply Prod.ext <;> split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem diamond_exact (p : Site) (r : ℕ) :
    (diamond p r).card = 1+2*r*(r+1) := by
  apply le_antisymm (diamond_card p r)
  induction r with
  | zero => simp [diamond]
  | succ m ih =>
    let F := (range 4 ×ˢ range (m+1)).image (shellPoint p (m+1))
    have hd : Disjoint (diamond p m) F := by
      apply disjoint_left.mpr
      intro v hv hw
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      have h := diamond_mem.mp hv
      rw [shell_eq p hu] at h;omega
    have hs : diamond p m ∪ F ⊆ diamond p (m+1) := by
      intro v hv
      apply diamond_mem.mpr
      rcases mem_union.mp hv with h|h
      · have := diamond_mem.mp h;omega
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
        exact le_of_eq (shell_eq p hu)
    have hc := card_le_card hs
    rw [card_union_of_disjoint hd] at hc
    unfold F at hc
    rw [card_image_of_injOn (shell_unique p),card_product,card_range,card_range] at hc
    nlinarith

lemma diamond_sum {r m : ℕ} (hm : m ≤ r) (p : Site) :
    (∑ v ∈ diamond p r, if v ∈ diamond p m then (1:ℤ) else 0) =
      1+2*(m:ℤ)*(m+1) := by
  have he : (diamond p r).filter (· ∈ diamond p m) = diamond p m := by
    ext v
    simp only [mem_filter,diamond_mem]
    omega
  rw [sum_boole,he,diamond_exact]
  push_cast; rfl

theorem capped_two_exact (p : Site) {a : ℕ} (ha : 1 ≤ a) :
    (∑ v ∈ diamond p a, capped a v p) = 2*(2*(a:ℤ)^2+1) := by
  unfold capped
  rw [sum_add_distrib,diamond_sum le_rfl,diamond_sum (by omega),Nat.cast_sub ha]
  push_cast;ring

theorem capped_four_exact {a : ℕ} (ha : 2 ≤ a) :
    (∑ p ∈ diamond 0 (a+2), cap (a+2) p) = 8*(a:ℤ)^2+12 := by
  let f := fun (m : ℕ) (p : Site) => if p ∈ diamond 0 m then (1:ℤ) else 0
  have he (p : Site) : cap (a+2) p = f (a+1) p+f a p+f (a-1) p+f (a-2) p := by
    simp only [cap,strength,f,diamond_mem]
    split_ifs <;> omega
  simp_rw [he,sum_add_distrib]
  unfold f
  rw [diamond_sum (by omega),diamond_sum (by omega),diamond_sum (by omega),
    diamond_sum (by omega),Nat.cast_sub ha,Nat.cast_sub (by omega : 1 ≤ a)]
  push_cast;ring

def maxDist (p q : Site) := max |p.1-q.1| |p.2-q.2|

theorem figure_one :
    node 4 1 0 = (5,3) ∧ node 4 0 1 = (-3,5) ∧
    (5:ℤ)*5-(-3)*3 = 34 ∧
    ([(0,0),(8,2),(2,-8),(10,-6)] : List Site).map (maxDist (4,-3)) = [4,5,5,6] ∧
    ([4,5,5,6] : List ℤ).map (fun d => max (6-d) 0) = [2,1,1,0] ∧
    (2:ℤ)+1+1+0 = 4 := by decide +kernel

theorem generators (a : ℝ) :
    (a+1)*(1-a)+(a-1)*(a+1) = 0 ∧
    (a+1)^2+(a-1)^2 = 2*a^2+2 ∧ (1-a)^2+(a+1)^2 = 2*a^2+2 := by
  exact ⟨by ring,by ring,by ring⟩

theorem diamond_determinant (R ε : ℝ) :
    |(R-ε)*(-(R-ε)) - (R-ε)*(R-ε)| = 2*(R-ε)^2 := by
  rw [show (R-ε)*(-(R-ε)) - (R-ε)*(R-ε) = -(2*(R-ε)^2) by ring,
    abs_neg,abs_of_nonneg (by positivity)]

set_option maxRecDepth 8192
lemma eighteen : (List.range 18).all
    (fun k => decide (4 ≤ sample 5 18 4 k [0])) = true := by decide +kernel

theorem comparison_five :
    Broadcast (standard 18 (-4)) 5 4 ∧
    Tendsto (ratio (standard 18 (-4))) atTop (𝓝 (1/18)) ∧
    upperDelta 5 4 = 1/20 ∧ (1:ℝ)/20 < 1/18 := by
  refine ⟨?_,?_,?_,by norm_num⟩
  · rw [standard_eq,finite_range]
    intro v
    let k := (v.1+4*v.2)%18
    have hk : k.toNat < 18 := by unfold k;omega
    have h := of_decide_eq_true (List.all_eq_true.mp eighteen k.toNat (List.mem_range.mpr hk))
    have he : stripe (18:ℕ) (- -4) 0 = {p | (p.1+4*p.2)%18 ∈ ([0]:List ℤ)} := by
      ext; simp [stripe]
    rw [he,sample_exact (by decide : 5 ≤ 5)]
    rw [Int.toNat_of_nonneg (by unfold k;omega : 0 ≤ k)] at h
    exact h
  · simpa using standard_limit (d:=18) (by decide) (-4)
  · have h := (theorem_11.2.2.2.1 5 (by decide)).1
    norm_num at h ⊢;exact h

#print axioms diamond_exact
#print axioms capped_two_exact
#print axioms capped_four_exact
#print axioms figure_one
#print axioms generators
#print axioms diamond_determinant
#print axioms comparison_five
end
end DemandFour
