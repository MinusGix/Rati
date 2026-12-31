/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Excursions

/-!
# An iterated-logarithm upper bound at the second moment endpoint

At each dyadic horizon of order 2^j, divide the time budget into
s ≍ log j blocks of length T. A fixed-time square-root bound makes
4s successive excursions past a constant times √T summably unlikely.
The jumps cost at most the sum of squared step bounds divided by √T.
This yields order √(n log log n) for the partial sums.

For singular likelihoods the gauge is the prior-essential bound in
units of √K. Resolution supplies both inputs, tightness at a fixed
date and integrability of the squared one-step bound. This upper
estimate asserts neither a sharp limsup constant nor a lower law.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.Gauge

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {G : Gauge X} {C M : ℝ}

private def slots (j : ℕ) := Nat.log 2 (j+1) + 1
private def length (j : ℕ) := 2^(j+1) / slots j + 1

private theorem cover (j : ℕ) :
    2^(j+1) ≤ slots j * length j ∧ slots j * length j ≤ 2 * 2^(j+1) := by
  have hs : slots j ≤ 2^j := Nat.succ_le_of_lt
    ((Nat.log_lt_self 2 (Nat.succ_ne_zero j)).trans_le Nat.lt_two_pow_self)
  unfold length
  refine ⟨(Nat.lt_mul_div_succ _ (show 0 < slots j by unfold slots; omega)).le, ?_⟩
  rw [Nat.mul_add, mul_one]
  have h := Nat.mul_div_le (2^(j+1)) (slots j)
  rw [pow_succ] at h ⊢
  omega

private theorem log_index : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n)] with m hm
  exact Nat.le_log_of_pow_le (by decide) hm

private theorem log_index_le {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
  have h := Nat.pow_log_le_self 2 hn.ne'
  have hp : (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ) := by exact_mod_cast h
  simpa only [log_pow] using log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n)) hp

private theorem size :
    ∀ᶠ n : ℕ in atTop, (slots (Nat.log 2 n) : ℝ) ≤ 6 * log (log n) := by
  filter_upwards [eventually_gt_atTop 0, Profile.log_top.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp Profile.log_top).eventually_ge_atTop 1] with n hn h₁ h₂
  let j := Nat.log 2 n
  have h : (j:ℝ) * log 2 ≤ log n := log_index_le hn
  have hj : (j:ℝ) + 1 ≤ 2^2 * log n := by
    linarith only [h₁, h, mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) j)]
  have hl := log_le_log (by positivity) hj
  rw [log_mul (by norm_num : (2:ℝ)^2 ≠ 0) (one_pos.trans_le h₁).ne', log_pow] at hl
  change 1 ≤ log (log n) at h₂
  have hm := log_index_le (Nat.succ_pos j)
  simp only [Nat.succ_eq_add_one] at hm
  push_cast at hm hl
  have hp := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (j+1)))
  change (↑(Nat.log 2 (j+1)+1) : ℝ) ≤ _
  push_cast
  linarith only [hm, hl, h₂, hp, Real.log_two_lt_d9]

private theorem weight (j : ℕ) :
    (1/2:ℝ)^(4 * slots j) * 4^(slots j) ≤ 1 / ((j:ℝ)+1)^2 := by
  have h : (j:ℝ)+1 ≤ 2^(slots j) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j+1)).le
  rw [pow_mul, ← mul_pow, show (1/2:ℝ)^4 * 4 = (2^2)⁻¹ by norm_num, inv_pow,
    pow_right_comm, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem histories (hc : 0 < C)
    (hh : ∀ n : ℕ, (law q).real (G.good n (C * √n))ᶜ ≤ 1/8) :
    ∀ᵐ z ∂law q, ∀ᶠ j in atTop,
      z ∉ G.exits (C * √(length j)) (4 * slots j) (2^(j+1)) := by
  let A (j : ℕ) := G.exits (C * √(length j)) (4 * slots j) (2^(j+1))
  have hb (j : ℕ) : (law q).real (A j) ≤ 1 / ((j:ℝ)+1)^2 := by
    refine (G.exit_bound (T := length j) ?_ _ _ _ (cover j).1).trans (weight j)
    refine (G.maximal (fun k hk => ?_)).trans ?_
    · refine (measureReal_mono (compl_subset_compl.mpr
        (G.mono _ _ _ (mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt (Nat.cast_le.mpr hk)) hc.le)))).trans ?_
      exact (hh k).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left (hh _) zero_le_two).trans (by norm_num)
  have hs : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply ae_eventually_notMem (s := A)
  refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal (∑' j : ℕ, 1 / ((j:ℝ)+1)^2))
    ?_ ENNReal.ofReal_lt_top)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact tsum_le_tsum fun j => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (by positivity)).mpr (hb j)


private theorem radius {s T n A u : ℝ} (hc : 0 < C) (hm : 0 < M)
    (ht : 0 < T) (hs : 0 ≤ s) (hn : 0 ≤ n)
    (h₁ : n ≤ s * T) (h₂ : s * T ≤ 4 * n) (h₃ : s ≤ 6 * u) (ha : A ≤ M * n) :
    3 * (4 * s) * (C * √T) + A / (C * √T) ≤
      √(24 * (12 * C + M/C)^2 * u * n) := by
  have hr : 0 < √T := by positivity
  have hq : A / (C * √T) ≤ M/C * (s * √T) := by
    rw [div_le_iff₀ (by positivity : 0 < C * √T)]
    refine (ha.trans (mul_le_mul_of_nonneg_left h₁ hm.le)).trans_eq ?_
    field_simp
    rw [sq_sqrt ht.le]
  calc
    _ ≤ (12 * C + M/C) * (s * √T) := by linarith only [hq]
    _ ≤ _ := by
      refine le_sqrt_of_sq_le ?_
      rw [mul_pow, mul_pow, sq_sqrt ht.le]
      have hh : s^2 * T ≤ 24 * u * n := by
        linarith only [mul_le_mul_of_nonneg_left h₂ hs, mul_le_mul_of_nonneg_right h₃ hn]
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)

/-- Explicitly retaining the dependence on the quantile and the
squared jump budget lets us estimate small L² remainders. -/
theorem iterated_log_bound (hs : G.Subadditive) (hc : 0 < C)
    (hh : ∀ n : ℕ, (law q).real (G.good n (C * √n))ᶜ ≤ 1/8) (hm : 0 < M)
    (hb : ∀ᵐ z ∂law q, ∃ U : ℕ → ℝ, (∀ j, 0 ≤ U j) ∧
      (∀ j, Blocks.data obs j z ∈ G.good 1 (√(U j))) ∧
      ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, U i) ≤ M * n) :
    ∀ᵐ z ∂law q, ∀ᶠ n in atTop,
      z ∈ G.good n (√(24 * (12 * C + M/C)^2 * log (log n) * n)) := by
  have he := histories hc hh
  filter_upwards [he, hb] with z hz hu
  obtain ⟨U, hu, hu', ha⟩ := hu
  filter_upwards [log_index.eventually hz, ha, size, eventually_gt_atTop 0]
    with n h₁ h₂ h₃ hn
  let j := Nat.log 2 n
  have ht : 0 < (length j:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hn' : n ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hl : n ≤ slots j * length j := hn'.trans (cover j).1
  have hr : slots j * length j ≤ 4 * n := by
    refine (cover j).2.trans ?_
    have h : 2^j ≤ n := Nat.pow_log_le_self 2 hn.ne'
    rw [pow_succ]
    omega
  have hx := accumulated hs (show 0 < C * √(length j) by positivity) hu hu' h₁ n hn'
  refine G.mono n _ _ ?_ hx
  push_cast
  exact radius hc hm ht (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hl) (by exact_mod_cast hr) h₃ h₂

/-- Upper iterated-logarithm law for subadditive gauges of independent
observations. The hypotheses ask only for a single quantile bound at
each fixed time and eventual control of the sum of squared jumps. -/
theorem iterated_log (hs : G.Subadditive)
    (hh : ∃ C ≥ (0 : ℝ), ∀ n : ℕ, (law q).real (G.good n (C * √n))ᶜ ≤ 1/8)
    (hm : ∃ M > (0 : ℝ), ∀ᵐ z ∂law q, ∃ U : ℕ → ℝ, (∀ j, 0 ≤ U j) ∧
      (∀ j, Blocks.data obs j z ∈ G.good 1 (√(U j))) ∧
      ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, U i) ≤ M * n) :
    ∃ K > (0 : ℝ), ∀ᵐ z ∂law q, ∀ᶠ n in atTop,
      z ∈ G.good n (√(K * log (log n) * n)) := by
  obtain ⟨c, h₀, hh⟩ := hh
  obtain ⟨M, hm, hb⟩ := hm
  let C := c + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨24 * (12 * C + M/C)^2, by positivity, iterated_log_bound hs hc ?_ hm hb⟩
  exact fun n => (measureReal_mono (compl_subset_compl.mpr (G.mono n _ _
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (sqrt_nonneg _))))).trans (hh n)

end Rati.SLT.Phase.Stream.Gauge

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω}
  {Xs : ℕ → Ω → X} {β l u : ℝ} (B : Basin q)

/-- A deterministic constant at the iterated logarithm scale. This
is a uniform-in-parameter estimate, up to a prior null set. -/
theorem deviation_lil (hiid : IsIIDSample q Xs P) :
    ∃ K > (0 : ℝ), ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      B.Deviation Xs (n, ω) (K * log (log n)) := by
  obtain ⟨K, hk, hh⟩ := Stream.Gauge.iterated_log B.subadditive
    (B.fluctuation_bound (1/8) (by norm_num)) B.step_sum
  refine ⟨K, hk, ?_⟩
  filter_upwards [(Stream.preserving hiid).quasiMeasurePreserving.ae hh] with ω hω
  filter_upwards [hω, eventually_gt_atTop 0,
    (tendsto_log_atTop.comp Profile.log_top).eventually_gt_atTop 0] with n h hn hl
  change 0 < log (log n) at hl
  exact B.deviation_of_controlled hn h (sq_sqrt (by positivity)).le

/-- One pathwise energy bound for the continuum of temperatures at
all sufficiently large effective sample sizes. -/
theorem error_lil (hiid : IsIIDSample q Xs P) :
    ∃ (C T : ℝ) (K : ℝ), 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ β > (0 : ℝ), T ≤ n * β →
        |B.energy β Xs (n, ω) - B.approximation β (n * β) Xs (n, ω)| ≤
          C + K * log (log n) * β / 2 := by
  obtain ⟨K, hk, hh⟩ := B.deviation_lil hiid
  obtain ⟨C, T, ht⟩ := B.deviation_error_bound (Xs := Xs)
  refine ⟨C, T, K, hk, ?_⟩
  filter_upwards [hh, B.ae_valid hiid] with ω hw hv
  filter_upwards [hw, (tendsto_log_atTop.comp Profile.log_top).eventually_gt_atTop 0]
    with n hn hl β hb he
  exact ht (n, ω) β _ (hv n) hn (mul_nonneg hk.le hl.le) hb he

/-- The Watanabe residual is O(log log n) almost surely uniformly on
a compact positive interval. This order alone need not settle a
multiplicity tie on a single stream. -/
theorem residual_lil (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u) :
    ∃ M > (0 : ℝ), ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ β ∈ Icc l u, |B.residual β Xs (n, ω)| ≤ M * log (log n) := by
  obtain ⟨K, hk, hh⟩ := B.deviation_lil hiid
  obtain ⟨C, T, ht⟩ := B.deviation_error_scaled (Xs := Xs) hl hu
  refine ⟨|C| + K * u / 2, by positivity, ?_⟩
  filter_upwards [hh, B.ae_valid hiid] with ω hw hv
  filter_upwards [hw, (tendsto_log_atTop.comp Profile.log_top).eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1:ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn he hp hT β hβ
  change 1 ≤ log (log n) at he
  have hz := mul_nonneg hk.le (zero_le_one.trans he)
  have h := ht (n, ω) β _ n (hv n) hn hz (hl.trans_le hβ.1) hT
    (mul_le_mul_of_nonneg_left hβ.1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hβ.2 (Nat.cast_nonneg _))
  rw [B.energy_eq, approximation, B.penalty_log hp,
    show ∀ x y z : ℝ, x + -y + z - (x - y) = z from by intros; ring] at h
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hβ.2 hz, le_abs_self C,
    le_mul_of_one_le_right (abs_nonneg C) he]

/-- No assumption on the observation alphabet. -/
theorem residual_sublog (hiid : IsIIDSample q Xs P) (hp : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => B.residual β Xs (n, ω) / log n) atTop (𝓝 0) := by
  obtain ⟨M, _, hh⟩ := B.residual_lil hiid hp hp
  filter_upwards [hh] with ω h
  have ht := Profile.logLog_div_log.const_mul M
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (log_natCast_nonneg _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hn _ ⟨le_rfl, le_rfl⟩) (log_natCast_nonneg _)

/-- One probability-one event for any positive effective sizes tending
to infinity with β log log n tending to zero. The temperature may be
chosen after seeing the entire trajectory. -/
theorem tempering_path (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ b : ℕ × Ω → ℝ,
      Tendsto (fun n => b (n, ω) * log (log n)) atTop (𝓝 0) →
      Tendsto (fun n => n * b (n, ω)) atTop atTop →
      B.Tempering Xs (Filter.map (fun n => (n, ω)) atTop) b := by
  obtain ⟨K, hk, hh⟩ := B.deviation_lil hiid
  filter_upwards [hh, B.ae_valid hiid] with ω hw hv b hb ht
  refine ⟨eventually_map.mpr (.of_forall hv), tendsto_map' ht,
    fun x => K * log (log x.1), eventually_map.mpr ?_, tendsto_map' ?_⟩
  · filter_upwards [hw, (tendsto_log_atTop.comp Profile.log_top).eventually_ge_atTop 0]
      with n hn he
    exact ⟨mul_nonneg hk.le he, hn⟩
  have h := hb.const_mul K
  rw [mul_zero] at h
  exact h.congr fun n => by dsimp; ring

/-- In particular, any asymptotically inverse-logarithmic schedule. -/
theorem tempering_log_path (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (b : ℕ × Ω → ℝ) (c : ℝ),
      Tendsto (fun n => b (n, ω) * log n) atTop (𝓝 c) →
      Tendsto (fun n => n * b (n, ω)) atTop atTop →
      B.Tempering Xs (Filter.map (fun n => (n, ω)) atTop) b := by
  filter_upwards [B.tempering_path hiid] with ω hw b c hb ht
  apply hw _ _ ht
  have h := hb.mul Profile.logLog_div_log
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  field_simp

theorem invLog_path (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, 0 < a →
      B.Tempering Xs (Filter.map (fun n => (n, ω)) atTop) (invLog a) := by
  filter_upwards [B.tempering_log_path hiid] with ω hw a ha
  have hn : Tendsto Prod.fst (Filter.map (fun n : ℕ => (n, ω)) atTop) atTop :=
    tendsto_map' tendsto_id
  exact hw _ a (tendsto_map'_iff.mp (invLog_mul a hn)) (tendsto_map'_iff.mp (invLog_scale ha hn))

end Rati.SLT.Phase.Basin
