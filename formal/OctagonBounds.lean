import Small
import OctagonData

namespace DemandFour.Oct
open Filter Finset
open scoped Topology
noncomputable section

/-- Paths in the infinite graph, of length at most the prescribed budget. -/
def reaches : ℕ → Vertex → Vertex → Prop
  | 0,u,v => u = v
  | n+1,u,v => u = v ∨ ∃ w ∈ neighbors u, reaches n w v

lemma ball_spec (n : ℕ) (u v : Vertex) : v ∈ ball n u ↔ reaches n u v := by
  induction n generalizing u with
  | zero => simp [ball,reaches,eq_comm]
  | succ n ih =>
    simp only [ball,List.mem_eraseDups,List.mem_cons,List.mem_flatMap,ih,reaches]
    exact or_congr eq_comm Iff.rfl

lemma ball_distinct (n : ℕ) (u : Vertex) : (ball n u).Nodup := by
  cases n with
  | zero => simp [ball]
  | succ =>
    have aux (xs ys : List Vertex) (hy : ys.Nodup) :
        (List.eraseDupsBy.loop (· == ·) xs ys).Nodup := by
      induction xs generalizing ys with
      | nil => simpa [List.eraseDupsBy.loop] using hy
      | cons x xs ih =>
        unfold List.eraseDupsBy.loop
        split
        · exact ih _ hy
        · next h =>
          apply ih
          refine List.nodup_cons.mpr ⟨fun hz => ?_,hy⟩
          have hh : ys.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hz,by simp⟩
          simp [hh] at h
    exact aux _ [] (by simp)

lemma shift_inj (p : Point) : Function.Injective (shift p) := by
  rintro ⟨⟨x,y⟩,j⟩ ⟨⟨u,v⟩,k⟩ h
  simpa [shift] using h

lemma shift_neighbors (p : Point) (u : Vertex) :
    neighbors (shift p u) = (neighbors u).map (shift p) := by
  simp [neighbors,shift,add_assoc]

lemma reaches_shift (p : Point) (n : ℕ) (u v : Vertex) :
    reaches n (shift p u) (shift p v) ↔ reaches n u v := by
  induction n generalizing u with
  | zero => simp only [reaches,(shift_inj p).eq_iff]
  | succ k ih =>
    simp only [reaches,(shift_inj p).eq_iff,shift_neighbors,List.mem_map]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨w,⟨x,hx,rfl⟩,hw⟩
      exact ⟨x,hx,(ih _).mp hw⟩
    · rintro ⟨w,hw,hr⟩
      exact ⟨_,⟨w,hw,rfl⟩,(ih _).mpr hr⟩

lemma more {n : ℕ} {u v : Vertex} (h : reaches n u v) : reaches (n+1) u v := by
  induction n generalizing u with
  | zero => exact Or.inl h
  | succ k ih =>
    rcases h with h|⟨x,hx,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨x,hx,ih h⟩

open Classical in
def distance (u v : Vertex) := if h : ∃ k, reaches k u v then Nat.find h else 0

lemma dist_spec (u v : Vertex) (huv : ∃ k, reaches k u v) (n : ℕ) :
    reaches n u v ↔ distance u v ≤ n := by
  classical
  rw [distance,dif_pos huv]
  refine ⟨fun h => Nat.find_min' _ h,fun h => ?_⟩
  induction n,h using Nat.le_induction with
  | base => exact Nat.find_spec huv
  | succ n _ ih => exact more ih

lemma ball_shift (p : Point) (k j : ℕ) :
    (ball k (p,j)).toFinset = (ball k ((0,0),j)).toFinset.image (shift p) := by
  ext v
  let u : Vertex := ((v.1.1-p.1,v.1.2-p.2),v.2)
  have he : shift p u = v := by simp [shift,u]
  have ht : shift p ((0,0),j) = (p,j) := by simp [shift]
  rw [← he,← ht]
  simp only [mem_image,List.mem_toFinset,ball_spec,reaches_shift,(shift_inj p).eq_iff,
    exists_eq_right]

def reception (c : Code) (t : ℕ) (u : Vertex) :=
  ∑ v ∈ (ball t u).toFinset, if tower c v then t-distance u v else 0

lemma indicator_sum (n d : ℕ) :
    (∑ k ∈ range n, if d ≤ k then 1 else 0) = n-d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    split <;> omega

theorem signal_eq (c : Code) (t : ℕ) (p : Point) (j : ℕ) :
    signal c t p j = reception c t (p,j) := by
  classical
  unfold signal reception
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  let u := (p,j)
  have hl (k : ℕ) (hk : k ∈ range t) :
      ((ball k ((0,0),j)).filter (fun v => tower c (shift p v))).length =
      ∑ v ∈ (ball t u).toFinset, if tower c v ∧ distance u v ≤ k then 1 else 0 := by
    rw [← List.toFinset_card_of_nodup ((ball_distinct _ _).filter _), List.toFinset_filter,
      ← card_filter]
    have hf : ((ball k ((0,0),j)).toFinset.filter (fun v => tower c (shift p v))).image
        (shift p) = (ball t u).toFinset.filter (fun v => tower c v ∧ distance u v ≤ k) := by
      rw [← filter_image (p:=fun v => tower c v = true),← ball_shift]
      ext v
      simp only [mem_filter,List.mem_toFinset,ball_spec]
      refine ⟨fun h => ?_,fun h => ?_⟩
      · have hd := (dist_spec u v ⟨k,h.1⟩ k).mp h.1
        exact ⟨(dist_spec u v ⟨k,h.1⟩ t).mpr (hd.trans (mem_range.mp hk).le),h.2,hd⟩
      · exact ⟨(dist_spec u v ⟨t,h.1⟩ k).mpr h.2.2,h.2.1⟩
    rw [← hf,card_image_of_injective _ (shift_inj p)]
  rw [sum_congr rfl hl,sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hv : tower c v = true
  · simp only [hv,true_and,if_true,indicator_sum,u]
  · simp [hv]

lemma periodic (c : Code) (hm : 0 < c.m) (p q : Point) (hp : residue c p = residue c q) (u : Vertex) :
    tower c (shift p u) = tower c (shift q u) := by
  have hs (x : Point) :
      residue c (shift x u).1 =
      (((residue c x : ℤ) + (u.1.1 + c.z*u.1.2)) % c.m).toNat := by
    have hn := Int.emod_nonneg (x.1+c.z*x.2) (by omega : (c.m:ℤ) ≠ 0)
    simp only [residue,shift,Int.toNat_of_nonneg hn,Int.emod_add_emod]
    congr 2; ring
  unfold tower
  rw [hs,hs,hp]
  rfl

def broadcasts (c : Code) (t : ℕ) := ∀ p j, j < 4 → 3 ≤ reception c t (p,j)

theorem covers {c : Code} (hm : 0 < c.m) {t : ℕ}
    (h : (signals c t).all (fun x => 3 ≤ x) = true) : broadcasts c t := by
  intro p j hj
  let x := residue c p
  have hx : x < c.m := by
    have he := Int.emod_lt_of_pos (p.1+c.z*p.2) (by omega : (0:ℤ)<c.m)
    unfold x residue; omega
  have he : residue c p = residue c (x,0) := by
    change x = residue c (x,0)
    simp [residue,Int.emod_eq_of_lt (show (0:ℤ) ≤ x by omega) (show (x:ℤ)<c.m by omega)]
  have hs : signal c t p j = signal c t (x,0) j := by
    unfold signal
    simp only [periodic c hm p (x,0) he]
  rw [← signal_eq,hs]
  have hmem : (x,j) ∈ census c := List.mem_flatMap.mpr
    ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨(x,j),hmem,rfl⟩))


/-- Tower count divided by the number of vertices in all the small squares
of the centered box. Each square has exactly four named vertices. -/
def fraction (c : Code) (n : ℕ) : ℝ :=
  (∑ p ∈ box n, ∑ j ∈ range 4, if tower c (p,j) then (1:ℝ) else 0) /
    (4 * (2*(n:ℝ)+1)^2)

lemma sum_div_local {α : Type} (s : Finset α) (f : α → ℝ) (b : ℝ) :
    (∑ i ∈ s, f i)/b = ∑ i ∈ s, f i / b := by
  simp only [div_eq_mul_inv,sum_mul]

lemma fraction_eq (c : Code) (hm : 0 < c.m) (n : ℕ) :
    fraction c n =
    (∑ h ∈ range c.m, ∑ j ∈ range 4, if bit c h j then
      ratio (stripe c.m c.z h) n else 0) / 4 := by
  classical
  have hp (p : Point) (h : ℕ) :
      (p ∈ stripe c.m c.z h) ↔ residue c p = h := by
    rw [stripe_mem]
    unfold residue
    have := Int.emod_nonneg (p.1+c.z*p.2) (by omega : (c.m:ℤ) ≠ 0)
    omega
  have hs (h j : ℕ) :
      (if bit c h j then ratio (stripe c.m c.z h) n else 0) =
      (∑ p ∈ box n, if residue c p = h then if bit c h j then (1:ℝ) else 0 else 0)
        / (2*(n:ℝ)+1)^2 := by
    by_cases hh : bit c h j = true
    · simp only [hh,if_true,ratio,live,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
        Nat.cast_zero,hp]
    · simp [hh]
  simp_rw [hs]
  simp only [← sum_div_local]
  rw [sum_comm (s:=range c.m)]
  unfold fraction
  rw [mul_comm (4:ℝ),← div_div]
  congr 2
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hx : residue c p ∈ range c.m := by
    rw [mem_range]
    have he := Int.emod_lt_of_pos (p.1+c.z*p.2) (by omega : (0:ℤ)<c.m)
    unfold residue; omega
  rw [sum_ite_eq,if_pos hx]
  rfl

lemma count_pop (c : Code) :
    ((pop c):ℝ) = ∑ h ∈ range c.m, ∑ j ∈ range 4,
      if bit c h j then (1:ℝ) else 0 := by
  have hx (l : List ℕ) :
      (((l.flatMap fun h => (List.range 4).map fun j => (h,j)).filter
        (fun hj => bit c hj.1 hj.2)).length : ℝ) =
      (l.map fun h => ∑ j ∈ range 4, if bit c h j then (1:ℝ) else 0).sum := by
    induction l with
    | nil => simp
    | cons h l ih =>
      rw [List.flatMap_cons,List.filter_append,List.length_append,Nat.cast_add,ih,
        List.map_cons,List.sum_cons,List.filter_map,List.length_map]
      congr 1
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,
        List.toFinset_range,card_filter]
      simp
  rw [← List.toFinset_range c.m, List.sum_toFinset _ List.nodup_range]
  exact hx _

theorem density (c : Code) (hm : 0 < c.m) :
    Tendsto (fraction c) atTop (𝓝 ((pop c:ℝ) / (4*c.m))) := by
  have ht (h : ℕ) (hh : h ∈ range c.m) (j : ℕ) (_ : j ∈ range 4) :
      Tendsto (fun n => if bit c h j then ratio (stripe c.m c.z h) n else 0)
        atTop (𝓝 ((if bit c h j then (1:ℝ) else 0) / c.m)) := by
    rw [mem_range] at hh
    by_cases hb : bit c h j = true
    · simp only [hb,if_true]
      exact stripe_limit hm (by omega) (by omega)
    · simp only [if_neg hb,zero_div]; exact tendsto_const_nhds
  have h := (tendsto_finsetSum (range c.m) fun i hi =>
    tendsto_finsetSum (range 4) (ht i hi)).div_const (4:ℝ)
  simp only [← sum_div_local,← count_pop,div_div,mul_comm (c.m:ℝ)] at h
  simpa only [funext (fraction_eq c hm),div_div,mul_comm (c.m:ℝ)] using h

def upper (t : ℕ) (d : ℝ) :=
  ∃ c, broadcasts c t ∧ Tendsto (fraction c) atTop (𝓝 d)

theorem appendix_a :
    upper 3 (15/62) ∧ upper 4 (13/108) ∧
    (15:ℝ)/62 < 11/45 ∧ (13:ℝ)/108 < 1/8 := by
  have h1 := first_table
  have h2 := second_table
  simp only [summary,Prod.mk.injEq] at h1 h2
  refine ⟨⟨a,covers (by decide) h1.2.2.1,?_⟩,⟨b,covers (by decide) h2.2.2.1,?_⟩,
    by norm_num,by norm_num⟩
  · have h := density a (by decide)
    rw [h1.1,show a.m = 31 from rfl] at h
    norm_num at h ⊢; exact h
  · have h := density b (by decide)
    rw [h2.1,show b.m = 27 from rfl] at h
    norm_num at h ⊢; exact h
#print axioms signal_eq
#print axioms appendix_a
end
end DemandFour.Oct
