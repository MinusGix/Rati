/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.MarkedPanels

/-!
# Optimal testing of two marked Poisson processes

Marks can have different intensities under the two laws, even when
their supports agree. For arbitrary finite alphabets, the TV curve
is continuous, has an explicit Hellinger tail bound and is strictly
increasing whenever any rate differs. Strictness uses the empty
first block and one sufficiently long run of a single symbol in the
independent increment. It does not require a revealing symbol.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Marks

open Filter Topology Real Set

namespace Counts

variable {Y : Type*} [Fintype Y] {a b : Y → ℝ} {s t : ℝ} {k i j : ℕ}

/-- Contribution to the minimum sum of errors from lists of length k. -/
def layer (a b : Y → ℝ) (k : ℕ) :=
  ∑ u : Fin k → Y, min (poisson a u) (poisson b u)

/-- Total variation at time t for rate vectors a and b. -/
def distance (a b : Y → ℝ) (t : ℝ) := 1 - ∑' k, layer (t • a) (t • b) k

theorem layer_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) : 0 ≤ layer a b k :=
  Finset.sum_nonneg fun u _ => le_min (poisson_nonneg ha u) (poisson_nonneg hb u)

theorem layer_le (a b : Y → ℝ) (k : ℕ) :
    layer a b k ≤ ∑ u : Fin k → Y, poisson a u :=
  Finset.sum_le_sum fun _ _ => min_le_left _ _

theorem summable (ha : 0 ≤ a) (hb : 0 ≤ b) : Summable (layer a b) :=
  .of_nonneg_of_le (layer_nonneg ha hb) (layer_le _ _) (poisson_sum a).summable

@[simp] theorem at_zero (a b : Y → ℝ) : distance a b 0 = 0 := by
  simp only [distance, zero_smul, layer, min_self, (poisson_sum _).tsum_eq, sub_self]

theorem range (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    distance a b t ∈ Ico (0 : ℝ) 1 := by
  have h := summable (smul_nonneg ht ha) (smul_nonneg ht hb)
  refine ⟨sub_nonneg.mpr ((h.tsum_le_tsum (layer_le _ _)
    (poisson_sum _).summable).trans_eq (poisson_sum _).tsum_eq),
      sub_lt_self _ (h.tsum_pos (layer_nonneg (smul_nonneg ht ha) (smul_nonneg ht hb)) 0 ?_)⟩
  simp [layer, poisson, word, lt_min_iff, exp_pos]

theorem total_smul (a : Y → ℝ) (s : ℝ) : total (s • a) = s * total a := by
  simp only [total, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

omit [Fintype Y] in
theorem word_smul (a : Y → ℝ) (s : ℝ) (u : Fin k → Y) :
    word (s • a) u = s ^ k * word a u := by
  simp [word, Finset.prod_mul_distrib]

theorem count_sum (a : Y → ℝ) (k : ℕ) :
    ∑ u : Fin k → Y, poisson a u = exp (-total a) * total a ^ k / k.factorial := by
  simp only [poisson, ← Finset.sum_div, ← Finset.mul_sum, sum_word]

theorem continuous_interval (ha : 0 ≤ a) (hb : 0 ≤ b) (T : ℝ) :
    ContinuousOn (distance a b) (Icc 0 T) := by
  refine continuousOn_const.sub (continuousOn_tsum (f := fun k t => layer (t • a) (t • b) k)
    (fun k => ?_) (NormedSpace.expSeries_div_hasSum_exp (T * total a)).summable ?_)
  · refine (continuous_finsetSum _ fun u _ => ?_).continuousOn
    exact ((continuous_poisson u).comp (continuous_id.smul continuous_const)).min
      ((continuous_poisson u).comp (continuous_id.smul continuous_const))
  intro k x hx
  have hz : 0 ≤ total a := Finset.sum_nonneg fun y _ => ha y
  rw [Real.norm_eq_abs, abs_of_nonneg (layer_nonneg (smul_nonneg hx.1 ha)
    (smul_nonneg hx.1 hb) _)]
  refine (layer_le _ _ _).trans ?_
  rw [count_sum, total_smul]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hu := mul_nonneg hx.1 hz
  exact (mul_le_of_le_one_left (pow_nonneg hu _) (exp_le_one_iff.mpr
    (neg_nonpos.mpr hu))).trans (pow_le_pow_left₀ hu (mul_le_mul_of_nonneg_right hx.2 hz) _)

theorem continuous (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousOn (distance a b) (Ici 0) := by
  intro t ht
  refine (continuous_interval ha hb (t + 1) t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin ?_
  exact inter_mem_nhdsWithin _ (ge_mem_nhds (lt_add_one _))

/-! ## Hellinger bound at long times -/

def midpoint (a b : Y → ℝ) (y : Y) := √(a y) * √(b y)

def decay (a b : Y → ℝ) := (total a + total b) / 2 - total (midpoint a b)

theorem decay_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) : 0 < decay a b := by
  rw [decay, sub_pos, total, total, total, ← Finset.sum_add_distrib, Finset.sum_div]
  have hp (y) : (a y + b y) / 2 - midpoint a b y = (√(a y) - √(b y)) ^ 2 / 2 := by
    unfold midpoint
    nlinarith [sq_sqrt (ha y), sq_sqrt (hb y)]
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  refine Finset.sum_lt_sum (fun y _ => sub_nonneg.mp ((hp y).symm ▸
    div_nonneg (sq_nonneg _) zero_le_two)) ⟨y, Finset.mem_univ _, sub_pos.mp ?_⟩
  rw [hp]
  have hne' : √(a y) ≠ √(b y) := by
    intro h
    exact hy ((sq_sqrt (ha y)).symm.trans (h ▸ sq_sqrt (hb y)))
  positivity

omit [Fintype Y] in
theorem word_midpoint (ha : 0 ≤ a) (hb : 0 ≤ b) (u : Fin k → Y) :
    (word (midpoint a b) u) ^ 2 = word a u * word b u := by
  simp only [word, ← Finset.prod_pow, ← Finset.prod_mul_distrib, midpoint,
    mul_pow, sq_sqrt (ha _), sq_sqrt (hb _)]

theorem hellinger_term (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (u : Fin k → Y) :
    min (poisson (t • a) u) (poisson (t • b) u) ≤
      exp (-(t * decay a b)) * poisson (t • midpoint a b) u := by
  have he : (exp (-(t * decay a b)) * poisson (t • midpoint a b) u) ^ 2 =
      poisson (t • a) u * poisson (t • b) u := by
    simp only [poisson, word_smul, total_smul, mul_pow, div_pow, word_midpoint ha hb,
      ← exp_nat_mul]
    rw [div_mul_div_comm, ← mul_div_assoc, ← mul_assoc (exp _) (exp _), ← exp_add,
      mul_mul_mul_comm (exp _) _ (exp _) _, ← exp_add]
    unfold decay
    push_cast
    ring_nf
  have h₁ := poisson_nonneg (smul_nonneg ht ha) u
  have h₂ := poisson_nonneg (smul_nonneg ht hb) u
  have h₃ : 0 ≤ midpoint a b := fun _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hp := mul_nonneg (exp_pos (-(t * decay a b))).le (poisson_nonneg (smul_nonneg ht h₃) u)
  rcases le_total (poisson (t • a) u) (poisson (t • b) u) with h|h
  · rw [min_eq_left h]; nlinarith
  rw [min_eq_right h]; nlinarith

theorem tail_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    1 - distance a b t ≤ exp (-(t * decay a b)) := by
  rw [distance, sub_sub_cancel]
  have he := (poisson_sum (t • midpoint a b)).mul_left (exp (-(t * decay a b)))
  rw [mul_one] at he
  refine le_trans ((summable (smul_nonneg ht ha) (smul_nonneg ht hb)).tsum_le_tsum
    (fun k => ?_) he.summable) he.tsum_eq.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => hellinger_term ha hb ht _

theorem limit (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    Tendsto (distance a b) atTop (𝓝 1) := by
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_mul_const (decay_pos ha hb hne)))
  have hl := ht.const_sub (1:ℝ)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · exact (eventually_ge_atTop 0).mono fun _ hx => sub_le_comm.mp (tail_bound ha hb hx)
  exact (eventually_ge_atTop 0).mono fun _ hx => (range ha hb hx).2.le

/-! ## Splitting the experiment into two intervals -/

/-- Minimum sum of errors on blocks of sizes i, j. -/
def joint (a b : Y → ℝ) (s t : ℝ) (i j : ℕ) :=
  ∑ u : Fin i → Y, ∑ v : Fin j → Y,
    min (poisson (s • a) u * poisson (t • a) v)
      (poisson (s • b) u * poisson (t • b) v)

def factor (s : ℝ) (i : ℕ) := s ^ i / i.factorial

def amount (a : Y → ℝ) (s : ℝ) (u : Fin k → Y) := exp (-(s * total a)) * word a u

theorem scaled (a : Y → ℝ) (s : ℝ) (u : Fin k → Y) :
    poisson (s • a) u = factor s k * amount a s u := by
  rw [poisson, word_smul, total_smul, factor, amount]
  ring

theorem split (a : Y → ℝ) (s t : ℝ) (u : Fin i → Y) (v : Fin j → Y) :
    poisson (s • a) u * poisson (t • a) v =
      factor s i * factor t j * amount a (s+t) (Fin.append u v) := by
  rw [scaled, scaled, mul_mul_mul_comm, amount, amount, amount,
    mul_mul_mul_comm (exp _) _ (exp _) _, ← exp_add, ← neg_add, ← add_mul]
  simp only [word, Fin.prod_univ_add (a := i) (b := j), Fin.append_left, Fin.append_right]

theorem joint_eq (a b : Y → ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (i j : ℕ) :
    joint a b s t i j = factor s i * factor t j *
      ∑ u : Fin (i+j) → Y, min (amount a (s+t) u) (amount b (s+t) u) := by
  have hp : 0 ≤ factor s i * factor t j := by unfold factor; positivity
  rw [← (Fin.appendEquiv i j).sum_comp (fun u =>
    min (amount a (s+t) u) (amount b (s+t) u)), Fintype.sum_prod_type]
  simp only [joint, split a, split b, Finset.mul_sum, mul_min_of_nonneg _ _ hp]
  rfl

theorem binomial (s t : ℝ) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k, factor s p.1 * factor t p.2 = factor (s+t) k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => factor s x * factor t y),
    factor, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : (k.choose i : ℝ) * i.factorial * (k-i).factorial = k.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi))
  unfold factor
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity), ← he]
  ring

theorem concatenate (a b : Y → ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k, joint a b s t p.1 p.2 =
      layer ((s+t) • a) ((s+t) • b) k := by
  have hp : 0 ≤ factor (s+t) k := by unfold factor; positivity
  simp only [layer, scaled, ← mul_min_of_nonneg _ _ hp, ← Finset.mul_sum]
  rw [← binomial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p h => ?_
  rw [joint_eq a b hs ht, Finset.mem_antidiagonal.mp h]

theorem joint_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) (i j : ℕ) :
    0 ≤ joint a b s t i j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_min
    (mul_nonneg (poisson_nonneg (smul_nonneg hs ha) _) (poisson_nonneg (smul_nonneg ht ha) _))
    (mul_nonneg (poisson_nonneg (smul_nonneg hs hb) _) (poisson_nonneg (smul_nonneg ht hb) _))

/-- Error of the rule that ignores the increment, disaggregated by
the two list lengths. -/
def old (a b : Y → ℝ) (s t : ℝ) (i j : ℕ) :=
  ∑ u : Fin i → Y, if poisson (s • a) u ≤ poisson (s • b) u then
    poisson (s • a) u * ∑ v : Fin j → Y, poisson (t • a) v else
    poisson (s • b) u * ∑ v : Fin j → Y, poisson (t • b) v

theorem old_sum (a b : Y → ℝ) (s t : ℝ) (i : ℕ) :
    HasSum (old a b s t i) (layer (s • a) (s • b) i) := by
  unfold old layer
  apply hasSum_sum
  intro u _
  split_ifs with h
  · simpa only [min_eq_left h, mul_one] using
      (poisson_sum (t • a)).mul_left (poisson (s • a) u)
  simpa only [min_eq_right (le_of_not_ge h), mul_one] using
    (poisson_sum (t • b)).mul_left (poisson (s • b) u)

theorem ignore (a b : Y → ℝ) (s t : ℝ) (i j : ℕ) :
    joint a b s t i j ≤ old a b s t i j := by
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => min_le_left _ _
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => min_le_right _ _

theorem inner_sum (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) (i : ℕ) :
    Summable (joint a b s t i) ∧
      ∑' j, joint a b s t i j ≤ layer (s • a) (s • b) i := by
  have h := old_sum a b s t i
  have hg := Summable.of_nonneg_of_le (joint_nonneg ha hb hs ht i)
    (ignore a b s t i) h.summable
  exact ⟨hg, (hg.tsum_le_tsum (ignore a b s t i) h.summable).trans_eq h.tsum_eq⟩

theorem outer_sum (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Summable (fun i => ∑' j, joint a b s t i j) :=
  .of_nonneg_of_le (fun i => tsum_nonneg (joint_nonneg ha hb hs ht i))
    (fun i => (inner_sum ha hb hs ht i).2) (summable (smul_nonneg hs ha) (smul_nonneg hs hb))

theorem split_sum {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' k, ∑ p ∈ Finset.antidiagonal k, f p) = ∑' i, ∑' j, f (i, j) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have he : Summable (fun x => f (e x)) := e.summable_iff.mpr hf
  rw [← hf.tsum_prod, ← e.tsum_eq f, he.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  exact (Finset.sum_finset_coe f (Finset.antidiagonal k)).symm

theorem add_time (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    distance a b (s+t) = 1 - ∑' i, ∑' j, joint a b s t i j := by
  let f (p : ℕ × ℕ) := joint a b s t p.1 p.2
  have hf : Summable f := (summable_prod_of_nonneg
    (show 0 ≤ f from fun _ => joint_nonneg ha hb hs ht _ _)).mpr
      ⟨fun i => (inner_sum ha hb hs ht i).1, outer_sum ha hb hs ht⟩
  have he : (fun k => ∑ p ∈ Finset.antidiagonal k, f p) =
      layer ((s + t) • a) ((s + t) • b) := funext (concatenate a b hs ht)
  have hx := split_sum hf
  rw [he] at hx
  unfold distance
  rw [hx]

/-- With a symbol of higher rate under the first state, some run of
that symbol can overcome any finite initial odds against it. -/
theorem repeated (hb : 0 ≤ b) (ht : 0 < t) {y : Y} (hy : b y < a y)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ∃ k, d * poisson (t • b) (fun _ : Fin k => y) <
      r * poisson (t • a) (fun _ : Fin k => y) := by
  have hp := (hb y).trans_lt hy
  have hx := mul_pos hr (exp_pos (-total (t • a)))
  have hz := mul_pos hd (exp_pos (-total (t • b)))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hx hz)
    (show (t * b y) / (t * a y) < 1 by
      rw [div_lt_one (mul_pos ht hp)]; exact mul_lt_mul_of_pos_left hy ht)
  rw [div_pow, div_lt_div_iff₀ (pow_pos (mul_pos ht hp) _) hz] at hk
  refine ⟨k, ?_⟩
  simp only [poisson, word, Pi.smul_apply, smul_eq_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith only [hk]

theorem gain (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 < t)
    (hne : a ≠ b) (htot : total b ≤ total a) :
    (∑' j, joint a b s t 0 j) < layer (s • a) (s • b) 0 := by
  obtain ⟨y, hy⟩ : ∃ y, b y < a y := by
    by_contra! h
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
    exact htot.not_gt (Finset.sum_lt_sum (fun i _ => h i)
      ⟨y, Finset.mem_univ _, (h y).lt_of_ne hy⟩)
  have hz (v : Y → ℝ) (u : Fin 0 → Y) : poisson (s • v) u = exp (-(s * total v)) := by
    simp [poisson, word, total_smul]
  obtain ⟨j, hj⟩ := repeated (a := a) hb ht hy
    (exp_pos (-(s * total a))) (exp_pos (-(s * total b)))
  have he := old_sum a b s t 0
  rw [← he.tsum_eq]
  refine Summable.tsum_lt_tsum (ignore a b s t 0) (i := j) ?_
    (inner_sum ha hb hs ht.le 0).1 he.summable
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => ?_
  rw [hz a u, hz b u, ite_eq_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left htot hs))), Finset.mul_sum]
  refine Finset.sum_lt_sum (fun v _ => min_le_left _ _) ?_
  exact ⟨fun _ => y, Finset.mem_univ _, (min_le_right _ _).trans_lt hj⟩

theorem improve (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 < t)
    (hne : a ≠ b) (htot : total b ≤ total a) :
    distance a b s < distance a b (s+t) := by
  rw [add_time ha hb hs ht.le, distance, sub_lt_sub_iff_left]
  exact Summable.tsum_lt_tsum (fun i => (inner_sum ha hb hs ht.le i).2)
    (gain ha hb hs ht hne htot) (outer_sum ha hb hs ht.le)
    (summable (smul_nonneg hs ha) (smul_nonneg hs hb))

theorem symm (a b : Y → ℝ) (s : ℝ) : distance a b s = distance b a s := by
  unfold distance layer
  simp_rw [min_comm (poisson (s • a) _) (poisson (s • b) _)]

/-- Strict gain for all times, including experiments where no single
symbol identifies its source. -/
theorem strict (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    StrictMonoOn (distance a b) (Ici 0) := by
  intro s hs t _ h
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ t = s + u := ⟨t - s, sub_pos.mpr h, by ring⟩
  rcases le_total (total b) (total a) with ht|ht
  · exact improve ha hb hs hu hne ht
  rw [symm a b, symm a b]
  exact improve hb ha hs hu hne.symm ht

theorem inverse (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) {δ : ℝ} (hd : δ ∈ Ioo (0 : ℝ) 1) :
    ∃! t, 0 < t ∧ distance a b t = δ := by
  obtain ⟨s, hs, hy⟩ :=
    ((eventually_gt_atTop 0).and ((limit ha hb hne).eventually_const_lt hd.2)).exists
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hs.le (continuous_interval ha hb s)
    (show δ ∈ Icc (distance a b 0) (distance a b s) from
      ⟨by rw [at_zero]; exact hd.1.le, hy.le⟩)
  have hp : 0 < t := ht.1.lt_of_ne fun h => by
    rw [← h, at_zero] at he
    exact hd.1.ne he
  exact ⟨t, ⟨hp, he⟩, fun u hu => (strict ha hb hne).injOn hu.1.le hp.le
    (hu.2.trans he.symm)⟩

end Counts
end Rati.SLT.Phase.Panel.Marks
