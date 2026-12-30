/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Settlement
import Mathlib.Probability.Moments.SubGaussian

/-!
# Simultaneous control of empirical frequencies

The first crossing decomposition for sums of independent sub-Gaussian
variables gives an exponential bound on a whole block. On dyadic blocks
the errors in squared, standardized counts are almost surely sublogarithmic.
Fixed-date tails also give a uniform exponential moment. These are two
different ways to control exceptional dates in a price series.

Only observations within a sample stream must be independent. The
frequency coordinates may be arbitrarily dependent. In particular their
sum may be exactly constant.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Real Set ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace PartialSums

variable {Y : ℕ → Ω → ℝ} {u : ℝ}

def total (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ i ∈ range n, Y i ω

private def first (Y : ℕ → Ω → ℝ) (u : ℝ) (n : ℕ) :=
  {ω | u ≤ total Y n ω ∧ ∀ i < n, total Y i ω < u}

private theorem measurable_first (hm : ∀ i, Measurable (Y i)) (u : ℝ) (n : ℕ) :
    MeasurableSet (first Y u n) := by
  have h (k) : Measurable (total Y k) := Finset.measurable_fun_sum _ fun i _ => hm i
  rw [first, Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_le measurable_const (h n)).inter (MeasurableSet.iInter fun i => ?_)
  by_cases hi : i < n
  · simpa [hi] using measurableSet_lt (h i) (measurable_const (a := u))
  · simp [hi]

private def extend (n : ℕ) (i : ℕ) (v : range n → ℝ) :=
  if h : i < n then v ⟨i, mem_range.mpr h⟩ else 0

omit [IsProbabilityMeasure P] in
private theorem first_indep (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (u v : ℝ) (n N : ℕ) :
    P.real (first Y u n ∩ {ω | -(∑ i ∈ Ico n N, Y i ω) < v}) =
      P.real (first Y u n) * P.real {ω | -(∑ i ∈ Ico n N, Y i ω) < v} := by
  let f (ω : Ω) (i : range n) := Y i ω
  let g (ω : Ω) (i : Finset.Ico n N) := Y i ω
  have hd : Disjoint (range n) (Ico n N) := Finset.disjoint_left.mpr
    fun _ h h' => (mem_range.mp h).not_ge (mem_Ico.mp h').1
  have h : IndepFun f g P := hi.indepFun_finset _ _ hd hm
  have he : ∀ i, Measurable (extend n i) := by
    intro i
    unfold extend
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have heq : first Y u n = f ⁻¹' first (extend n) u n := by
    ext ω
    have ht (k) (hk : k ≤ n) : total (extend n) k (f ω) = total Y k ω := by
      refine sum_congr rfl fun i hi' => ?_
      simp [extend, (mem_range.mp hi').trans_le hk, f]
    simp only [first, mem_ofPred_eq, Set.mem_preimage, ht n le_rfl]
    exact and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' fun hi' => by rw [ht i (le_of_lt hi')]
  have heq' : {ω | -(∑ i ∈ Ico n N, Y i ω) < v} =
      g ⁻¹' {z : Finset.Ico n N → ℝ | -(∑ i, z i) < v} := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_preimage, g]
    rw [sum_coe_sort _ (fun i => Y i ω)]
  have ht : MeasurableSet {z : Finset.Ico n N → ℝ | -(∑ i, z i) < v} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [heq, heq', measureReal_def, h.measure_inter_preimage_eq_mul _ _
    (measurable_first he u n) ht, ENNReal.toReal_mul]
  rfl

/-- Maximal inequality via the first upward crossing. An independent
remaining sum has probability at least one half to preserve half of
the crossed threshold whenever the estimate is nontrivial. -/
theorem maximal (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (hg : ∀ i, HasSubgaussianMGF (Y i) 1 P) {N : ℕ} (hN : 0 < N) (hu : 0 < u) :
    P.real {ω | ∃ k ≤ N, 2*u ≤ total Y k ω} ≤ 2 * exp (-u^2 / (2 * N)) := by
  classical
  let b := exp (-u^2 / (2 * N))
  by_cases hb : b < 1 / 2
  swap
  · exact measureReal_le_one.trans (by change 1 ≤ 2 * b; linarith)
  let A := first Y (2*u)
  let B (n : ℕ) := {ω | -(∑ i ∈ Ico n N, Y i ω) < u}
  have hmB (n : ℕ) : MeasurableSet (B n) := measurableSet_lt
    (Finset.measurable_fun_sum _ (fun i _ => hm i)).neg measurable_const
  have hp (n : ℕ) (hn : n ≤ N) : 1 / 2 ≤ P.real (B n) := by
    have ht : P.real (B n)ᶜ ≤ b := by
      rcases eq_or_lt_of_le hn with rfl | hlt
      · simp [B, hu, b, (exp_pos _).le]
      have hd := (HasSubgaussianMGF.sum_of_iIndepFun hi (c := fun _ => 1)
        (s := Ico n N) (fun i _ => hg i)).neg.measure_ge_le hu.le
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico, NNReal.coe_natCast,
        Pi.neg_apply] at hd
      refine (measureReal_mono ?_).trans (hd.trans (exp_le_exp.mpr ?_))
      · intro ω hω
        simp only [B, mem_compl_iff, mem_ofPred_eq, not_lt] at hω
        exact hω
      · rw [neg_div, neg_div, neg_le_neg_iff]
        have hn' : 0 < (↑(N - n) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N n) (by norm_num))
    rw [measureReal_compl (hmB n), probReal_univ] at ht
    linarith
  have hA (n) : MeasurableSet (A n) := measurable_first hm _ _
  have hd : Set.PairwiseDisjoint (↑(range (N+1))) A := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun ω hi' hj' => ?_
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact (hj'.2 _ hl).not_ge hi'.1
    · exact (hi'.2 _ hl).not_ge hj'.1
  have hh : {ω | ∃ k ≤ N, 2*u ≤ total Y k ω} ⊆ ⋃ i ∈ range (N+1), A i := by
    rintro ω ⟨k,hk,hk'⟩
    have h : ∃ k, 2*u ≤ total Y k ω := ⟨k,hk'⟩
    exact Set.mem_iUnion₂.mpr ⟨Nat.find h,
      mem_range.mpr (Nat.lt_succ_of_le ((Nat.find_min' h hk').trans hk)),
      Nat.find_spec h, fun i hi' => lt_of_not_ge (Nat.find_min h hi')⟩
  have hd' : Set.PairwiseDisjoint (↑(range (N+1))) (fun i => A i ∩ B i) :=
    fun _ hi' _ hj' hij => (hd hi' hj' hij).mono inter_subset_left inter_subset_left
  have hsub : (⋃ i ∈ range (N+1), A i ∩ B i) ⊆ {ω | u ≤ total Y N ω} := by
    intro ω hω
    obtain ⟨i, hi', h₁, h₂⟩ := Set.mem_iUnion₂.mp hω
    have e := sum_range_add_sum_Ico (fun j => Y j ω) (Nat.le_of_lt_succ (mem_range.mp hi'))
    have ha := h₁.1
    simp only [B, mem_ofPred_eq, total] at ha h₂ ⊢
    linarith
  have ht : P.real {ω | u ≤ total Y N ω} ≤ b := by
    simpa only [NNReal.coe_one, mul_one, total, b] using
      (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hi (n := N)
        (fun i _ => hg i) hu.le)
  refine (measureReal_mono hh (measure_ne_top _ _)).trans ?_
  rw [measureReal_biUnion_finset hd (fun i _ => hA i) (fun _ _ => measure_ne_top _ _)]
  have hlast := (measureReal_mono (μ := P) hsub (measure_ne_top _ _)).trans ht
  rw [measureReal_biUnion_finset hd' (fun i _ => (hA i).inter (hmB i))
    (fun _ _ => measure_ne_top _ _)] at hlast
  have hhalf : (∑ i ∈ range (N+1), P.real (A i)) * (1 / 2) ≤ b := by
    rw [Finset.sum_mul]
    refine le_trans (sum_le_sum ?_) hlast
    intro i h
    rw [show P.real (A i ∩ B i) = _ from first_indep hi hm _ _ _ _]
    exact mul_le_mul_of_nonneg_left (hp _ (Nat.le_of_lt_succ (mem_range.mp h))) measureReal_nonneg
  change _ ≤ 2 * b
  linarith

private theorem either_sign (x t : ℝ) (h : t ≤ x ^ 2) : √t ≤ x ∨ √t ≤ -x :=
  le_abs.mp (sqrt_le_iff.mpr ⟨abs_nonneg _, by rwa [sq_abs]⟩)

/-- Exponential control of the maximum, in the normalization needed for
the empirical process. -/
theorem maximal_sq (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (hg : ∀ i, HasSubgaussianMGF (Y i) 1 P) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ k ≤ N, t * N ≤ total Y k ω ^ 2} ≤ 4 * exp (-t / 8) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · exact measureReal_le_one.trans (by norm_num)
  let u := √(t * N) / 2
  have hu : 0 < u := by unfold u; positivity
  have h₁ := maximal hi hm hg hN hu
  have hi' : iIndepFun (-Y) P := hi.comp (fun _ x => -x) fun _ => measurable_id.neg
  have h₂ := maximal hi' (fun i => (hm i).neg) (fun i => (hg i).neg) hN hu
  have he : -u^2 / (2 * N) = -t / 8 := by
    unfold u
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  have he' : 2 * u = √(t * N) := by unfold u; ring
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by rw [he]; ring)))
  rintro ω ⟨k, hk, hk'⟩
  rcases either_sign _ _ hk' with h | h
  · exact .inl ⟨k, hk, he'.le.trans h⟩
  · refine .inr ⟨k, hk, ?_⟩
    simpa only [he', total, Pi.neg_apply, sum_neg_distrib] using h

/-- Sharper single-date estimate for the exponential moment. -/
theorem square_tail (hi : iIndepFun Y P) (hg : ∀ i, HasSubgaussianMGF (Y i) 1 P)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ total Y n ω ^ 2 / n} ≤ 2 * exp (-t / 2) := by
  have h : HasSubgaussianMGF (total Y n) n P := by
    unfold total
    simpa using HasSubgaussianMGF.sum_of_iIndepFun hi (c := fun _ => 1)
      (s := range n) (fun i _ => hg i)
  have hu : 0 ≤ √(t * n) := sqrt_nonneg _
  have he : -(√(t * n))^2 / (2 * (↑(n : ℝ≥0) : ℝ)) = -t / 2 := by
    rw [sq_sqrt (by positivity), NNReal.coe_natCast]
    field_simp
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (h.measure_ge_le hu) (h.neg.measure_ge_le hu)).trans_eq (by rw [he]; ring)))
  intro ω hω
  exact either_sign _ _ ((le_div_iff₀ (by positivity : (0:ℝ) < n)).mp hω)

omit [IsProbabilityMeasure P] in
private theorem nat_log_top : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

/-- Sublogarithmic square fluctuation almost surely. The block estimate
avoids a union bound over all the dates in an exponentially long block. -/
theorem ae_sublog (hi : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (hg : ∀ i, HasSubgaussianMGF (Y i) 1 P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, total Y n ω ^ 2 / n ≤ ε * log n := by
  let t (j : ℕ) := ε * (j * log 2) / 2
  let bad (j : ℕ) := {ω | ∃ k ≤ 2^(j+1), t j * (↑(2^(j+1) : ℕ) : ℝ) ≤ total Y k ω ^ 2}
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hs : Summable (fun j => 4 * exp (-t j / 8)) := by
    let b := -(ε * log 2) / 16
    have hb : b < 0 := by
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hε h₂)) (by norm_num)
    refine ((summable_geometric_of_lt_one (exp_pos b).le
      (exp_lt_one_iff.mpr hb)).mul_left 4).congr fun j => ?_
    rw [← exp_nat_mul]
    unfold b t
    ring_nf
  have ht : ∑' j, P (bad j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' j, 4 * exp (-t j / 8))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    refine tsum_le_tsum fun j => ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (maximal_sq hi hm hg (by positivity) (by unfold t; positivity))
  filter_upwards [ae_eventually_notMem ht] with ω hw
  filter_upwards [nat_log_top.eventually hw, eventually_gt_atTop 0] with n hn hn'
  let j := Nat.log 2 n
  have hl : (2:ℝ)^j ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn'.ne'
  have hl' : (j : ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) hl
  have hlt : total Y n ω ^ 2 < t j * (↑(2^(j+1) : ℕ) : ℝ) :=
    lt_of_not_ge fun h => hn ⟨n, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le, h⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
  refine hlt.le.trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  calc
    _ = ε * (j * log 2) * 2^j := by dsimp only [t]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hl' hε.le) hl
      (by positivity) (by have : 0 ≤ log n := le_trans (by positivity) hl'; positivity)

end PartialSums

/-- A common nonnegative error controlling the log evidence in a
whole finite family. Its scale is standardized so that all positive
exponential moments below `1 / 2` are uniformly bounded. -/
structure Noise (P : Measure Ω) (D : ℕ → Ω → ℝ) : Prop where
  nonneg : ∀ n ω, 0 ≤ D n ω
  measurable : ∀ n, Measurable (D n)
  tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ t ≥ (0 : ℝ),
    P.real {ω | t ≤ D n ω} ≤ C * exp (-t / 2)
  sublog : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ᶠ n in atTop, D n ω ≤ ε * log n

namespace Noise

variable {D : ℕ → Ω → ℝ} {a : ℝ}

omit [IsProbabilityMeasure P] in
/-- A common full-measure event for every positive log tolerance. -/
theorem log_ratio (h : Noise P D) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => D n ω / log n) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [ae_all_iff.mpr fun k : ℕ =>
    h.sublog (k + 1 : ℝ)⁻¹ (by positivity)] with ω hw
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (div_nonneg (h.nonneg n ω) (log_natCast_nonneg _)), fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds ha)).exists
  filter_upwards [hw k, Profile.log_top.eventually_gt_atTop 0] with n hn hn'
  exact ((div_le_iff₀ hn').mpr hn).trans_lt hk

/-- Uniform moment bound by summing over integer thresholds. -/
theorem moment (h : Noise P D) (ha : 0 ≤ a) (ha' : a < 1 / 2) :
    ∃ B : ℝ, ∀ n, Integrable (fun ω => exp (a * D n ω)) P ∧
      ∫ ω, exp (a * D n ω) ∂P ≤ B := by
  obtain ⟨C, hc, ht⟩ := h.tail
  let v (j : ℕ) := exp (a * (j + 1)) * (C * exp (-↑j / 2))
  have hv (j) : 0 ≤ v j := by unfold v; positivity
  have hs : Summable v := by
    refine ((summable_geometric_of_lt_one (exp_pos (a - 1 / 2)).le
      (exp_lt_one_iff.mpr (by linarith))).mul_left (C * exp a)).congr fun j => ?_
    rw [← exp_nat_mul, mul_assoc, ← exp_add]
    unfold v
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  refine ⟨∑' j, v j, fun n => ?_⟩
  let U (j : ℕ) := {ω | (j:ℝ) ≤ D n ω}
  let f (j : ℕ) := (U j).indicator (fun _ => ENNReal.ofReal (exp (a * (j + 1))))
  have hm (j) : MeasurableSet (U j) := measurableSet_le measurable_const (h.measurable n)
  have hi : ∫⁻ ω, ENNReal.ofReal (exp (a * D n ω)) ∂P ≤ ENNReal.ofReal (∑' j, v j) := by
    refine le_trans (b := ∫⁻ ω, ∑' j, f j ω ∂P) (lintegral_mono ?_) ?_
    · intro ω
      refine le_trans ?_ (le_tsum (fun j => f j ω) ⌊D n ω⌋₊)
      dsimp only [f]
      rw [Set.indicator_of_mem (show ω ∈ U _ from Nat.floor_le (h.nonneg n ω))]
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le ha))
    · rw [lintegral_tsum (f := f) (fun j => (measurable_const.indicator (hm j)).aemeasurable),
        ENNReal.ofReal_tsum_of_nonneg hv hs]
      refine tsum_le_tsum fun j => ?_
      dsimp only [f, v]
      rw [lintegral_indicator_const (hm j), ENNReal.ofReal_mul (exp_pos _).le,
        ← ofReal_measureReal]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (ht n j (Nat.cast_nonneg _))) _
  have he := (Real.measurable_exp.comp ((h.measurable n).const_mul a)).aestronglyMeasurable (μ := P)
  refine ⟨⟨he, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_exp]
    exact hi.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le) he]
    exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hv) hi

/-- A summable profile remains summable after this random inflation.
This covers the critical power where sacrificing any positive power
of the sample size would destroy the test. -/
theorem ae_summable_on (h : Noise P D) (t : ℕ → ℕ)
    (ha : 0 ≤ a) (ha' : a < 1 / 2) {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hs : Summable r) :
    ∀ᵐ ω ∂P, Summable (fun n => exp (a * D (t n) ω) * r n) := by
  obtain ⟨B, hb⟩ := h.moment ha ha'
  refine ae_summable_of_mean (fun n => (hb (t n)).1.mul_const (r n)) (hs.mul_left B) ?_
  filter_upwards with n
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hr n)),
    integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hb (t n)).2 (hr n)

theorem ae_summable (h : Noise P D) (ha : 0 ≤ a) (ha' : a < 1 / 2) {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hs : Summable r) :
    ∀ᵐ ω ∂P, Summable (fun n => exp (a * D n ω) * r n) :=
  h.ae_summable_on id ha ha' hr hs

end Noise

section Coordinates

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Largest squared standardized deviation in any coordinate. -/
def maxSquare (Y : I → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  Finset.univ.sup' univ_nonempty fun i => PartialSums.total (Y i) n ω ^ 2 / n

theorem maxSquare_noise (Y : I → ℕ → Ω → ℝ) (hi : ∀ i, iIndepFun (Y i) P)
    (hm : ∀ i n, Measurable (Y i n)) (hg : ∀ i n, HasSubgaussianMGF (Y i n) 1 P) :
    Noise P (maxSquare Y) where
  nonneg n ω := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact le_trans (by positivity : 0 ≤ PartialSums.total (Y i) n ω ^ 2 / n)
      (le_sup' (fun j => PartialSums.total (Y j) n ω ^ 2 / n) (mem_univ i))
  measurable n := by
    have he : maxSquare Y n = Finset.univ.sup' univ_nonempty
        (fun i ω => PartialSums.total (Y i) n ω ^ 2 / n) := by
      funext ω
      rw [Finset.sup'_apply]
      rfl
    rw [he]
    refine Finset.measurable_sup' _ fun i _ => ?_
    exact ((Finset.measurable_fun_sum _ (fun j _ => hm i j)).pow_const 2).div_const _
  tail := by
    have hc : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    refine ⟨Fintype.card I * 2, by positivity, fun n t ht => ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · rcases eq_or_lt_of_le ht with rfl | ht
      · exact measureReal_le_one.trans (by simp; linarith)
      · have he : {ω | t ≤ maxSquare Y 0 ω} = ∅ := by
          ext ω
          simp [maxSquare, ht.not_ge]
        rw [he, measureReal_empty]
        positivity
    let A i := {ω | t ≤ PartialSums.total (Y i) n ω ^ 2 / n}
    refine (measureReal_mono (s₂ := ⋃ i, A i) ?_ (measure_ne_top _ _)).trans
      ((measureReal_iUnion_fintype_le A).trans ?_)
    · intro ω hω
      obtain ⟨i, _, he⟩ := exists_mem_eq_sup' univ_nonempty
        (fun i => PartialSums.total (Y i) n ω ^ 2 / n)
      exact Set.mem_iUnion.mpr ⟨i, le_trans hω he.le⟩
    · exact (sum_le_sum fun i _ => PartialSums.square_tail (hi i) (hg i) hn ht).trans_eq
        (by simp [mul_assoc])
  sublog ε hε := by
    filter_upwards [ae_all_iff.mpr fun i =>
      PartialSums.ae_sublog (hi i) (hm i) (hg i) hε] with ω hw
    filter_upwards [eventually_all.mpr hw] with n hn
    exact Finset.sup'_le _ _ fun i _ => hn i

/-- Largest partial sum through a horizon, normalized at that
horizon. This gives a *single* random envelope on a whole geometric
block, even for sample-dependent choices of dates within the block. -/
def peak (Y : I → ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :=
  (range (N+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero N)) fun n =>
    maxSquare Y n ω * n / (4 * N)

omit [MeasurableSpace Ω] in
theorem peak_dominates {Y : I → ℕ → Ω → ℝ} {n N : ℕ} (hn : 0 < n) (hl : n ≤ N)
    {C : ℝ} (hc : (N : ℝ) ≤ C * n) (ω : Ω) :
    maxSquare Y n ω ≤ 4 * C * peak Y N ω := by
  have ht : 0 < (N : ℝ) := Nat.cast_pos.mpr (hn.trans_le hl)
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb : 0 < C := pos_of_mul_pos_left (ht.trans_le hc) hp.le
  have hm : 0 ≤ maxSquare Y n ω := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact le_trans (by positivity : 0 ≤ PartialSums.total (Y i) n ω ^ 2 / n)
      (le_sup' (fun j => PartialSums.total (Y j) n ω ^ 2 / n) (mem_univ i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_sup' (fun k => maxSquare Y k ω * k / (4 * N))
      (mem_range.mpr (Nat.lt_succ_of_le hl))) (by positivity : 0 ≤ 4 * C))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hc hm]

theorem peak_noise (Y : I → ℕ → Ω → ℝ) (hi : ∀ i, iIndepFun (Y i) P)
    (hm : ∀ i n, Measurable (Y i n)) (hg : ∀ i n, HasSubgaussianMGF (Y i n) 1 P) :
    Noise P (peak Y) where
  nonneg n ω := by
    refine le_trans ?_ (le_sup' (fun k => maxSquare Y k ω * k / (4 * n))
      (mem_range.mpr (Nat.succ_pos _)))
    simp
  measurable n := by
    have he : peak Y n = (range (n+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero n))
        (fun k ω => maxSquare Y k ω * k / (4 * n)) := by
      funext ω
      rw [Finset.sup'_apply]
      rfl
    rw [he]
    exact Finset.measurable_sup' _ fun k _ =>
      (((maxSquare_noise Y hi hm hg).measurable k).mul_const _).div_const _
  tail := by
    have hc : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    refine ⟨4 * Fintype.card I, by positivity, fun N t ht => ?_⟩
    rcases N.eq_zero_or_pos with rfl | hN
    · rcases eq_or_lt_of_le ht with rfl | ht
      · exact measureReal_le_one.trans (by simp; linarith)
      · have he : {ω | t ≤ peak Y 0 ω} = ∅ := by ext ω; simp [peak, ht.not_ge]
        rw [he, measureReal_empty]
        positivity
    let A (i : I) := {ω | ∃ k ≤ N, 4 * t * N ≤ PartialSums.total (Y i) k ω ^ 2}
    refine (measureReal_mono (s₂ := ⋃ i, A i) ?_ (measure_ne_top _ _)).trans
      ((measureReal_iUnion_fintype_le A).trans ?_)
    · intro ω hω
      obtain ⟨n, hn, he⟩ := exists_mem_eq_sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero N))
        (fun k => maxSquare Y k ω * k / (4 * N))
      obtain ⟨i, _, he'⟩ := exists_mem_eq_sup' univ_nonempty
        (fun i => PartialSums.total (Y i) n ω ^ 2 / n)
      have h := (le_div_iff₀ (by positivity : (0:ℝ) < 4 * N)).mp (le_trans hω he.le)
      refine Set.mem_iUnion.mpr ⟨i, n, Nat.le_of_lt_succ (mem_range.mp hn), ?_⟩
      rw [maxSquare, he'] at h
      rcases n.eq_zero_or_pos with rfl | hn'
      · simp only [Nat.cast_zero, mul_zero] at h
        linarith [sq_nonneg (PartialSums.total (Y i) 0 ω)]
      rw [div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)] at h
      linarith
    · refine (sum_le_sum fun i _ => PartialSums.maximal_sq (hi i) (hm i) (hg i)
        hN (show 0 ≤ 4 * t by positivity)).trans_eq ?_
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring_nf
  sublog ε hε := by
    filter_upwards [(maxSquare_noise Y hi hm hg).sublog ε hε] with ω hw
    obtain ⟨k, hk⟩ := eventually_atTop.mp hw
    let M := ∑ n ∈ range k, maxSquare Y n ω
    filter_upwards [(Profile.log_top.const_mul_atTop hε).eventually_ge_atTop M,
      eventually_gt_atTop 0] with n hn hp
    refine Finset.sup'_le _ _ fun m hm' => ?_
    have hl := Nat.le_of_lt_succ (mem_range.mp hm')
    have h₀ := (maxSquare_noise Y hi hm hg).nonneg
    have hub : maxSquare Y m ω ≤ ε * log n := by
      rcases lt_or_ge m k with h|h
      · exact (single_le_sum (f := fun j => maxSquare Y j ω)
          (fun j _ => h₀ j _) (mem_range.mpr h)).trans hn
      rcases m.eq_zero_or_pos with rfl | hm
      · simpa using (hk 0 h).trans (by
          simpa using mul_nonneg hε.le (log_natCast_nonneg n) :
            ε * log (↑(0 : ℕ) : ℝ) ≤ ε * log n)
      exact (hk m h).trans (mul_le_mul_of_nonneg_left
        (log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hl)) hε.le)
    refine le_trans ?_ hub
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hl])
      (h₀ _ _)

/-- A maximal bound for an entire block of dates. Unlike a union
bound over the dates, its cost does not grow with the horizon. -/
theorem maxSquare_block (Y : I → ℕ → Ω → ℝ) (hi : ∀ i, iIndepFun (Y i) P)
    (hm : ∀ i n, Measurable (Y i n)) (hg : ∀ i n, HasSubgaussianMGF (Y i n) 1 P)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ n ∈ Set.Icc N (2 * N), t ≤ maxSquare Y n ω} ≤
      4 * Fintype.card I * exp (-t / 16) := by
  let A (i : I) := {ω | ∃ n ≤ 2 * N, t / 2 * (↑(2 * N : ℕ) : ℝ) ≤
    PartialSums.total (Y i) n ω ^ 2}
  refine (measureReal_mono (s₂ := ⋃ i, A i) ?_ (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le A).trans ?_)
  · rintro ω ⟨n, ⟨hl, hu⟩, hn⟩
    obtain ⟨i, _, he⟩ := exists_mem_eq_sup' univ_nonempty
      (fun i => PartialSums.total (Y i) n ω ^ 2 / n)
    have h := (le_div_iff₀ (Nat.cast_pos.mpr (hN.trans_le hl) : 0 < (n : ℝ))).mp
      (le_trans hn he.le)
    refine Set.mem_iUnion.mpr ⟨i, n, hu, le_trans ?_ h⟩
    push_cast
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl : (N : ℝ) ≤ n) ht]
  · refine (sum_le_sum fun i _ => PartialSums.maximal_sq (hi i) (hm i) (hg i)
      (show 0 < 2 * N by omega) (show 0 ≤ t / 2 by positivity)).trans_eq ?_
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring_nf

/-- Splitting the error probability δ into weights 1/((j+1)(j+2))
on dyadic blocks gives only a double logarithm in the horizon. -/
def budget (k : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  16 * log (4 * k * (j + 1 : ℝ) * (j + 2 : ℝ) / δ)

private theorem budget_sum {δ : ℝ} (hδ : 0 < δ) :
    HasSum (fun j : ℕ => δ / ((j + 1 : ℝ) * (j + 2 : ℝ))) δ := by
  let f (j : ℕ) := δ / (j + 1 : ℝ)
  have he (j : ℕ) : δ / ((j + 1 : ℝ) * (j + 2 : ℝ)) = f j - f (j + 1) := by
    simp only [f, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    field_simp
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  simp_rw [he, sum_range_sub']
  have hh : Tendsto f atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simpa [f] using hh.const_sub (f 0)

/-- A single confidence statement for every coordinate and date.
No assumption on dependence across coordinates is needed. -/
theorem maxSquare_anytime (Y : I → ℕ → Ω → ℝ) (hi : ∀ i, iIndepFun (Y i) P)
    (hm : ∀ i n, Measurable (Y i n)) (hg : ∀ i n, HasSubgaussianMGF (Y i n) 1 P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P {ω | ∃ n : ℕ, 0 < n ∧ budget (Fintype.card I) δ (Nat.log 2 n) ≤ maxSquare Y n ω} ≤
      ENNReal.ofReal δ := by
  let k := Fintype.card I
  let A (j : ℕ) := {ω | ∃ n ∈ Set.Icc (2 ^ j) (2 * 2 ^ j),
    budget k δ j ≤ maxSquare Y n ω}
  refine (measure_mono (t := ⋃ j, A j) ?_).trans ((measure_iUnion_le A).trans ?_)
  · rintro ω ⟨n, hn, ht⟩
    refine Set.mem_iUnion.mpr ⟨Nat.log 2 n, n, ⟨Nat.pow_log_le_self 2 hn.ne', ?_⟩, ht⟩
    simpa [pow_succ', Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hs := budget_sum hδ.1
  conv_rhs => rw [← hs.tsum_eq]
  have hp := hδ.1
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  refine tsum_le_tsum fun j => ?_
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Fintype.card_pos (α := I)
  have hx : 1 ≤ 4 * (k : ℝ) * (j + 1 : ℝ) * (j + 2 : ℝ) / δ := by
    rw [one_le_div hp]
    refine hδ.2.trans ?_
    have hj : 1 ≤ (j : ℝ) + 1 := by simp
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) hj) (by linarith)
  have ht : 0 ≤ budget k δ j := mul_nonneg (by norm_num) (log_nonneg hx)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (maxSquare_block Y hi hm hg (by positivity : 0 < 2 ^ j) ht).trans_eq ?_
  change 4 * (k : ℝ) * exp (-budget k δ j / 16) = _
  rw [budget, neg_div, mul_div_cancel_left₀ _ (by norm_num : (16:ℝ) ≠ 0),
    exp_neg, exp_log (one_pos.trans_le hx)]
  have hk' : (0 : ℝ) < k := one_pos.trans_le hk
  field_simp

end Coordinates

end Rati.SLT.Phase
