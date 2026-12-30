/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Observable

/-!
# A family of local ideals for one empirical market

The denominator picks the best learning coefficient and multiplicity
among the minimum-loss basins. Test every observable at those common
exponents. A basin can have zero limiting mass yet still determine
whether the aggregate discount series diverges.

The proof normalizes all empirical integrals at the same reference
fit and works on the common finite-alphabet count event. At effective
size comparable to nʳ, r < 1/2, even incompatible optimal references
are allowed. At larger sublinear powers we require agreement of the
minimum-loss references almost everywhere.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory Filter Real Set SingularLearningTheory Frequencies Disclosure
open scoped ENNReal Topology

variable {X Ω I : Type*} [MeasurableSpace X] {q : Measure X}
  {Xs : ℕ → Ω → X} {ω : Ω} {u : ℕ → ℝ} {r : ℝ}
  (B C : Basin q) [Fintype X] [Nonempty X]

/-- A deterministic estimate at every power strictly below the scale
of centered fluctuations. There is no exceptional event for the choice
of reference. -/
theorem fit_bound (hw : Tame q Xs ω) (hr : r < 1 / 2) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ r * |B.fit Xs (n, ω) - B.loss| ≤ M := by
  let E := ∫ x, (B.reference x) ^ 2 ∂q
  have ht := (isLittleO_log_rpow_atTop (by linarith : 0 < 1 - 2*r)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  refine ⟨E / 2 + weight q / 8, ?_⟩
  filter_upwards [hw.control, ht.eventually_le_const one_pos, eventually_gt_atTop 0]
    with n hd hl hn
  have hp : 0 < (n : ℝ) := by positivity
  have hV := rpow_pos_of_pos hp r
  have he := hw.bound n hn B.reference _ hV
  have hD : (n : ℝ) ^ r * countError q Xs n ω ≤ n / (n : ℝ) ^ r := by
    change log n / (n : ℝ) ^ (1 - 2*r) ≤ 1 at hl
    rw [div_le_iff₀ (by positivity), one_mul, rpow_sub hp, rpow_one,
      two_mul, rpow_add hp] at hl
    refine (mul_le_mul_of_nonneg_left (hd.trans hl) hV.le).trans_eq ?_
    field_simp
  have h' : (n : ℝ) ^ r * weight q / 8 * countError q Xs n ω ≤
      (n / (n : ℝ) ^ r) * (weight q / 8) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (div_nonneg (weight_nonneg q) (by norm_num)))
    exact le_of_eq (by ring)
  rw [show B.fit Xs (n, ω) - B.loss = -((∑ i ∈ Finset.range n, B.reference (Xs i ω)) -
    n * ∫ x, B.reference x ∂q) / n by
      unfold fit loss expectedNegativeLogLikelihood empiricalNegativeLogLikelihood reference
      field_simp
      ring, abs_div, abs_neg, abs_of_pos hp, ← mul_div_assoc, div_le_iff₀ hp,
      mul_comm ((n : ℝ) ^ r), ← le_div_iff₀ hV]
  refine he.trans ((add_le_add le_rfl h').trans_eq ?_)
  unfold E
  ring

theorem fit_limit (hw : Tame q Xs ω) :
    Tendsto (fun n => B.fit Xs (n, ω)) atTop (𝓝 B.loss) := by
  obtain ⟨M, hm⟩ := B.fit_bound hw (by norm_num : (1 : ℝ)/3 < 1/2)
  have ht := (tendsto_const_nhds (x := M)).div_atTop
    ((tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ)/3)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [hm, eventually_gt_atTop 0] with n hn hp
  rw [Function.comp_apply, Real.norm_eq_abs, le_div_iff₀ (by positivity), mul_comm]
  exact hn

/-- Agreement of a pair of leading references is unnecessary below
the square-root calendar. -/
def Compatible (r : ℝ) := r < 1 / 2 ∨ B.reference =ᵐ[q] C.reference

theorem fit_gap (hw : Tame q Xs ω) (hc : B.Compatible C r) (he : B.loss = C.loss) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ r * |B.fit Xs (n, ω) - C.fit Xs (n, ω)| ≤ M := by
  rcases hc with hr|hr
  · obtain ⟨A, ha⟩ := B.fit_bound hw hr
    obtain ⟨D, hd⟩ := C.fit_bound hw hr
    refine ⟨A + D, ?_⟩
    filter_upwards [ha, hd] with n hb hc
    rw [he] at hb
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ C.loss _) (by positivity :
      0 ≤ (n : ℝ) ^ r)).trans ?_
    rw [mul_add, abs_sub_comm C.loss]
    exact add_le_add hb hc
  refine ⟨0, Eventually.of_forall fun n => ?_⟩
  have h : B.fit Xs (n, ω) = C.fit Xs (n, ω) :=
    congrArg (fun z : ℝ => -z / n) (Finset.sum_congr (s₁ := Finset.range n) rfl
      fun i _ => ae_iff_of_countable.mp hr _ (hw.support i))
  rw [h, sub_self, abs_zero, mul_zero]


/-- The empirical reference difference admits upper and lower
population envelopes, with only a bounded additive error. -/
theorem fit_window (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hl : C.loss ≤ B.loss) (hc : B.loss = C.loss → B.Compatible C r) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * u n * (B.fit Xs (n, ω) - C.fit Xs (n, ω)) ∈
        Icc ((n : ℝ) ^ r * (a * (B.loss - C.loss)) - M)
          ((n : ℝ) ^ r * (b * (B.loss - C.loss)) + M) := by
  obtain ⟨a, ha, b, hb, he⟩ := hu.scale
  rcases hl.eq_or_lt with h|h
  · obtain ⟨M, hm⟩ := B.fit_gap C hw (hc h.symm) h.symm
    refine ⟨a, ha, b, hb, b * M, ?_⟩
    filter_upwards [he, hm, hu.positive] with n hn hm' hp
    rw [h, sub_self, mul_zero, mul_zero, mul_zero, mul_zero, zero_sub,
      zero_add, mem_Icc, ← abs_le, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * u n)]
    refine (mul_le_mul_of_nonneg_right hn.2 (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hm' hb.le
  have ht := (B.fit_limit hw).sub (C.fit_limit hw)
  have hd := sub_pos.mpr h
  refine ⟨a / 2, by positivity, b * 2, by positivity, 0, ?_⟩
  filter_upwards [he, ht.eventually (le_mem_nhds (half_lt_self hd)),
    ht.eventually_le_const (show B.loss - C.loss < 2 * (B.loss - C.loss) by linarith)]
    with n hn hlo hhi
  rw [sub_zero, add_zero]
  constructor
  · refine le_trans ?_ (mul_le_mul hn.1 hlo (half_pos hd).le
      ((mul_nonneg ha.le (by positivity)).trans hn.1))
    exact le_of_eq (by ring)
  refine le_trans (mul_le_mul hn.2 hhi ((half_pos hd).le.trans hlo) (by positivity)) ?_
  exact le_of_eq (by ring)

/-- Excess relative to the loss of the common champion C. -/
def relativeLoss (w : Fin B.d → ℝ) := B.excess w + (B.loss - C.loss)

def relativeKernel (Xs : ℕ → Ω → X) (ω : Ω) (u : ℕ → ℝ) (n : ℕ) (w : Fin B.d → ℝ) :=
  exp (-(n * u n * (B.fit Xs (n, ω) - C.fit Xs (n, ω)))) * B.kernel (u n) Xs n ω w

omit [Fintype X] [Nonempty X] in
theorem relative_measurable (Xs : ℕ → Ω → X) (ω : Ω) (u : ℕ → ℝ) (n : ℕ) :
    Measurable (B.relativeKernel C Xs ω u n) :=
  measurable_const.mul (B.kernel_measurable ..)

theorem relative_window (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hl : C.loss ≤ B.loss) (hc : B.loss = C.loss → B.Compatible C r) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      LikelihoodBounds B.W (B.relativeLoss C) (B.relativeKernel C Xs ω u n)
        a b M ((n : ℝ) ^ r) := by
  obtain ⟨a, ha, b, hb, z, hz⟩ := B.annealed_window hw hu
  obtain ⟨a', ha', b', hb', M, hm⟩ := B.fit_window C hw hu hl hc
  refine ⟨min a a', lt_min ha ha', max b b', lt_max_of_lt_left hb, z + M, ?_⟩
  filter_upwards [hz, hm] with n h h' w hw'
  have hp := B.standing.rfv.excessLoss_nonneg w hw'
  have ht := rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) r
  have hd := sub_nonneg.mpr hl
  have hu' := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
    (le_max_left b b') hp) (mul_le_mul_of_nonneg_right (le_max_right b b') hd)) ht
  have hl' := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
    (min_le_left a a') hp) (mul_le_mul_of_nonneg_right (min_le_right a a') hd)) ht
  obtain ⟨lo, hi⟩ := h w hw'
  unfold relativeKernel relativeLoss
  unfold excess at *
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    linarith [h'.2]
  refine le_trans (mul_le_mul_of_nonneg_left hi (exp_pos _).le) ?_
  rw [← exp_add, exp_le_exp]
  linarith [h'.1]


/-- The shared denominator scale, including the common sample fit. -/
def normalizer (Xs : ℕ → Ω → X) (ω : Ω) (u : ℕ → ℝ) (r : ℝ) (n : ℕ) :=
  exp (-(u n * (n * B.fit Xs (n, ω)))) * laplaceIntegral B.base B.W B.excess ((n : ℝ) ^ r)

/-- Local contribution, normalized by the same denominator scale
for all basins and all changes of prior. -/
def part (ν : Measure (Fin B.d → ℝ)) (Xs : ℕ → Ω → X) (ω : Ω)
    (u : ℕ → ℝ) (r : ℝ) (n : ℕ) :=
  (∫ w in B.W, B.relativeKernel C Xs ω u n w ∂ν) /
    laplaceIntegral C.base C.W C.excess ((n : ℝ) ^ r)

variable {ν : Measure (Fin B.d → ℝ)} {g : (Fin B.d → ℝ) → ℝ}

omit [Fintype X] [Nonempty X] in
theorem part_nonneg (ν : Measure (Fin B.d → ℝ)) (Xs : ℕ → Ω → X) (ω : Ω)
    (u : ℕ → ℝ) (r : ℝ) (n : ℕ) : 0 ≤ B.part C ν Xs ω u r n :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
    (laplace_ge ..)

omit [Fintype X] [Nonempty X] in
theorem part_mul (ν : Measure (Fin B.d → ℝ)) (Xs : ℕ → Ω → X) (ω : Ω)
    (u : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    B.part C ν Xs ω u r n = (exp (-(u n * (n * B.fit Xs (n, ω)))) *
      ∫ w in B.W, B.kernel (u n) Xs n ω w ∂ν) / C.normalizer Xs ω u r n := by
  unfold part normalizer relativeKernel
  rw [integral_const_mul, mul_div_mul_comm, ← exp_sub, mul_div_assoc,
    show -(n * u n * (B.fit Xs (n, ω) - C.fit Xs (n, ω))) =
      -(u n * (n * B.fit Xs (n, ω))) - -(u n * (n * C.fit Xs (n, ω))) by ring]

theorem part_base (hw : Tame q Xs ω) (u : ℕ → ℝ) (r : ℝ) {n : ℕ} (hn : 0 < n) :
    B.part C B.base Xs ω u r n =
      evidence B.p B.W B.φ (u n) Xs n ω / C.normalizer Xs ω u r n := by
  rw [part_mul, B.evidence_kernel hw.support _ hn]

theorem part_charged (hw : Tame q Xs ω) (hg : Cost B.base B.W g)
    (u : ℕ → ℝ) (r : ℝ) {n : ℕ} (hn : 0 < n) :
    B.part C (weightedPrior B.base g) Xs ω u r n =
      B.charged g (u n) Xs n ω / C.normalizer Xs ω u r n := by
  rw [part_mul, B.charged_kernel hg hw.support _ hn]

variable [IsProbabilityMeasure q] [MeasurableSingletonClass X]

omit [Fintype X] [Nonempty X] in
theorem relative_data [Finite X] (hl : C.loss ≤ B.loss) (hf : ν B.W ≠ ⊤) :
    Sublevel.Data ν B.W (B.relativeLoss C) :=
  ⟨B.law.region, hf, B.law.measurable.add_const _, fun w hw =>
    add_nonneg (B.law.nonneg w hw) (sub_nonneg.mpr hl)⟩

theorem part_bounds (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hl : C.loss ≤ B.loss) (hc : B.loss = C.loss → B.Compatible C r) (hf : ν B.W ≠ ⊤) :
    let R := fun a => Sublevel.ratio ν B.W (B.relativeLoss C) C.base C.W C.excess r a 1
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      exp (-M) * R b n ≤ B.part C ν Xs ω u r n ∧ B.part C ν Xs ω u r n ≤ exp M * R a n := by
  obtain ⟨a, ha, b, hb, M, he⟩ := B.relative_window C hw hu hl hc
  refine ⟨a, ha, b, hb, M, ?_⟩
  filter_upwards [he] with n hn
  have h := (B.relative_data C hl hf).integral_bounds (B.relative_measurable ..) ha.le hb.le
    (by positivity) hn
  simp only [Sublevel.ratio, one_mul, part, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right h.1 (laplace_ge ..),
    div_le_div_of_nonneg_right h.2 (laplace_ge ..)⟩

omit [Fintype X] [Nonempty X] in
theorem relative_budget [Finite X] (hl : C.loss ≤ B.loss) (ν : Measure (Fin B.d → ℝ))
    (s t : ℝ) : Sublevel.Bounded ν B.W (B.relativeLoss C) s t ↔
      (B.loss = C.loss → Sublevel.Bounded ν B.W B.excess s t) := by
  rcases hl.eq_or_lt with h|h
  · have he : B.relativeLoss C = B.excess := by funext w; simp [relativeLoss, h]
    simp only [he, h, true_implies]
  refine iff_of_true ?_ (fun he => (h.ne' he).elim)
  rw [Sublevel.bounded_iff]
  refine compare_series (fun _ => mul_nonneg (Sublevel.weight_nonneg ..)
    (sublevelVol_nonneg ..)) (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))) ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp Sublevel.radius_limit).1.eventually_lt_const
    (sub_pos.mpr h)] with n hn
  have hz : B.W ∩ {w | B.relativeLoss C w ≤ Sublevel.radius n} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    exact hn.not_ge ((le_add_of_nonneg_left (B.law.nonneg w hw.1)).trans hw.2)
  simp [sublevelVol, hz]

/-- The test for an individual contribution is independent of the
cost at every strictly suboptimal basin. -/
theorem part_iff (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hl : C.loss ≤ B.loss) (hc : B.loss = C.loss → B.Compatible C r) (hf : ν B.W ≠ ⊤) :
    Summable (B.part C ν Xs ω u r) ↔
      (B.loss = C.loss → Sublevel.Bounded ν B.W B.excess (C.lam + r⁻¹) (C.m - 1)) := by
  rw [← B.relative_budget C hl]
  obtain ⟨a, ha, b, hb, M, he⟩ := B.part_bounds C hw hu hl hc hf
  have hd := B.relative_data C hl hf
  constructor
  · intro h
    refine (Sublevel.summable_ratio_iff hd C.law hu.pos hb one_pos).mp
      ((summable_mul_left_iff (exp_pos (-M)).ne').mp ?_)
    exact compare_series (fun _ => mul_nonneg (exp_pos _).le (Sublevel.ratio_nonneg ..))
      h (he.mono fun _ hn => hn.1)
  intro h
  exact compare_series (B.part_nonneg C ν Xs ω u r)
    (((Sublevel.summable_ratio_iff hd C.law hu.pos ha one_pos).mpr h).mul_left (exp M))
    (he.mono fun _ hn => hn.2)


/-- The order that governs the unweighted denominator. -/
def Trailing := C.loss < B.loss ∨ C.loss = B.loss ∧
    (C.lam < B.lam ∨ C.lam = B.lam ∧ B.m ≤ C.m)

omit [Fintype X] [Nonempty X] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
theorem Trailing.loss_le {B C : Basin q} (h : B.Trailing C) : C.loss ≤ B.loss :=
  h.elim LT.lt.le fun he => he.1.le

omit [Fintype X] [Nonempty X] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
theorem penalty_order (h : C.lam < B.lam ∨ C.lam = B.lam ∧ B.m ≤ C.m) :
    ∀ᶠ t in atTop, laplaceScale B.lam B.m t ≤ laplaceScale C.lam C.m t := by
  by_cases t : C.lam = B.lam ∧ B.m = C.m
  · exact Eventually.of_forall fun _ => by rw [t.1, t.2]
  have hh' : C.lam < B.lam ∨ C.lam = B.lam ∧ B.m < C.m :=
    h.imp_right fun he => ⟨he.1, he.2.lt_of_ne fun e => t ⟨he.1, e⟩⟩
  have hh := (tendsto_llcScale_div_atTop (p := C.lam) (q := B.lam)
    (r := (C.m : ℝ)) (s := (B.m : ℝ)) (hh'.imp_right fun e => ⟨e.1, Nat.cast_lt.mpr e.2⟩)).comp
      tendsto_inv_atTop_nhdsGT_zero
  filter_upwards [hh.eventually_ge_atTop 1, eventually_gt_atTop 1] with t he ht
  rw [laplaceScale_eq_llcScale_inv (one_pos.trans ht),
    laplaceScale_eq_llcScale_inv (one_pos.trans ht)]
  have hm : t⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (one_pos.trans ht), inv_lt_one_of_one_lt₀ ht⟩
  exact (one_le_div (llcScale_pos hm)).mp he

omit [Fintype X] [Nonempty X] in
theorem partition_order [Finite X] (h : C.lam < B.lam ∨ C.lam = B.lam ∧ B.m ≤ C.m)
    {a : ℝ} (ha : 0 < a) :
    ∃ M > (0 : ℝ), ∀ᶠ t in atTop,
      laplaceIntegral B.base B.W B.excess (a * t) ≤ M * laplaceIntegral C.base C.W C.excess t := by
  have hb := B.law
  have hc := C.law
  obtain ⟨_, _, b, hb', hu⟩ := uniform_laplace_bounds hb.law hb.region hb.finite
    hb.measurable hb.nonneg
  obtain ⟨c, hc', _, _, hl⟩ := uniform_laplace_bounds hc.law hc.region hc.finite
    hc.measurable hc.nonneg
  obtain ⟨d, hd, he⟩ := B.law.dilation (inv_pos.mpr ha)
  refine ⟨d * b / c, by positivity, ?_⟩
  filter_upwards [B.penalty_order C h, (tendsto_id.const_mul_atTop ha).eventually he,
    eventually_ge_atTop (2 : ℝ)] with t ht hd' ht'
  rw [inv_mul_cancel_left₀ ha.ne'] at hd'
  apply hd'.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hc']
  have hi := (hu t ht').2.trans (mul_le_mul_of_nonneg_left ht hb'.le)
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hd.le) hc'.le)
    (by rw [mul_assoc d b, mul_comm (d * _) c, mul_left_comm c, mul_left_comm c b]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hl t ht').1 hb'.le) hd.le)

theorem bounded_part (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hl : B.Trailing C) (hc : B.loss = C.loss → B.Compatible C r) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, B.part C B.base Xs ω u r n ≤ M := by
  rcases hl with h|⟨h, hm⟩
  · have hs := (B.part_iff C hw hu h.le hc B.law.finite).mpr fun he => (h.ne' he).elim
    exact ⟨1, one_pos, hs.tendsto_atTop_zero.eventually_le_const one_pos⟩
  obtain ⟨a, ha, _, _, z, he⟩ := B.part_bounds C hw hu h.le hc B.law.finite
  obtain ⟨M, hM, hM'⟩ := B.partition_order C hm ha
  have ht := (tendsto_rpow_atTop hu.pos).comp tendsto_natCast_atTop_atTop
  have hf : B.relativeLoss C = B.excess := by funext w; simp [relativeLoss, h]
  refine ⟨exp z * M, by positivity, ?_⟩
  filter_upwards [he, ht.eventually hM'] with n hn h'
  refine hn.2.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [Sublevel.ratio, hf, one_mul, div_le_iff₀ (C.law.positive (by positivity))]
  exact h'

theorem positive_part (hw : Tame q Xs ω) (hu : PowerCalendar u r) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ B.part B B.base Xs ω u r n := by
  have hc : B.loss = B.loss → B.Compatible B r := fun _ => .inr EventuallyEq.rfl
  obtain ⟨_, _, b, hb, z, he⟩ := B.part_bounds B hw hu le_rfl hc B.law.finite
  obtain ⟨d, hd, hd'⟩ := B.law.dilation hb
  have ht := (tendsto_rpow_atTop hu.pos).comp tendsto_natCast_atTop_atTop
  have hf : B.relativeLoss B = B.excess := by funext w; simp [relativeLoss]
  refine ⟨exp (-z) * d⁻¹, by positivity, ?_⟩
  filter_upwards [he, ht.eventually hd'] with n hn h'
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) hn.1
  rw [Sublevel.ratio, hf, one_mul, le_div_iff₀ (B.law.positive (by positivity)),
    inv_mul_le_iff₀ hd]
  exact h'


variable (D : I → Basin q) (j : I)

omit [Fintype X] [Nonempty X] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
theorem trailing_of_optimal (hj : Optimal (profiles D 1) j) (i : I) :
    (D i).Trailing (D j) := by
  rcases hj.eq_or_ahead i with h|h
  · have hl := congrArg Profile.linear h
    have ha := congrArg Profile.logCoeff h
    have hm := congrArg Profile.logLogCoeff h
    simp only [profiles, profile, Profile.basin, one_mul, sub_left_inj,
      Nat.cast_inj] at hl ha hm
    exact .inr ⟨hl, .inr ⟨ha, hm.ge⟩⟩
  rw [profiles, profiles, profile, profile, Profile.basin_ahead_iff one_pos] at h
  exact h.imp_right fun e => ⟨e.1, e.2.imp_right fun t => ⟨t.1, t.2.le⟩⟩

variable [Fintype I] (g : ∀ i, (Fin (D i).d → ℝ) → ℝ) {v : I → ℝ}

/-- Actual empirical posterior costs. Priors, dimensions and observables
may vary between components. Fixed prior masses need only be positive. -/
def pooledDiscounts (v : I → ℝ) (Xs : ℕ → Ω → X) (ω : Ω) (u : ℕ → ℝ) : Pay :=
  fun n => (∑ i, v i * (D i).charged (g i) (u n) Xs n ω) /
    pooledEvidence D v (u n) Xs n ω

/-- The actual posterior mass of one component with prior weight v i.
The temperature may depend on the observed path. -/
def share (i : I) (v : I → ℝ) (Xs : ℕ → Ω → X) (ω : Ω) (u : Pay) : Pay :=
  fun n => v i * evidence (D i).p (D i).W (D i).φ (u n) Xs n ω /
    pooledEvidence D v (u n) Xs n ω

omit [Fintype X] [Nonempty X] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
theorem share_mem (hv : ∀ i, 0 < v i) (i : I) (Xs : ℕ → Ω → X) (ω : Ω) (u : Pay) (n : ℕ) :
    share D i v Xs ω u n ∈ Icc (0 : ℝ) 1 := by
  let Z (j : I) := v j * evidence (D j).p (D j).W (D j).φ (u n) Xs n ω
  have hp (j) : 0 ≤ Z j := mul_nonneg (hv j).le (setIntegral_nonneg
    (D j).standing.compact.measurableSet fun w hw =>
      mul_nonneg (exp_pos _).le ((D j).prior.nonneg hw))
  have hs : 0 ≤ ∑ j, Z j := Finset.sum_nonneg fun j _ => hp j
  exact ⟨div_nonneg (hp i) hs, div_le_one_of_le₀
    (Finset.single_le_sum (f := Z) (fun j _ => hp j) (Finset.mem_univ i)) hs⟩

omit [Fintype X] [Nonempty X] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
/-- The same probability-one event works for all prior weights,
temperatures, components and sample sizes. -/
theorem ae_share [MeasurableSpace Ω] [Nonempty I] {P : Measure Ω}
    (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ u : Pay, ∀ n i,
      share D i v Xs ω u n =
        posterior (energies D (u n) Xs (n, ω) + fun j => -log (v j)) i := by
  have h := ae_all_iff.mpr fun i => ae_all_iff.mpr fun n =>
    ae_regular (D i).standing (D i).prior (D i).zeroSet hiid n
  filter_upwards [h] with ω hw v hv u n i
  have he (j : I) : exp (-(energies D (u n) Xs (n, ω) j + -log (v j))) =
      v j * evidence (D j).p (D j).W (D j).φ (u n) Xs n ω := by
    rw [energies, energy, freeEnergy, ← neg_add, neg_neg, exp_add,
      exp_log (hw j n (u n)).2, exp_log (hv j), mul_comm]
  simp only [share, pooledEvidence, posterior_apply, Pi.add_apply, he]

omit [Fintype X] [Nonempty X] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
theorem share_indicator [DecidableEq I] (i : I) (v : I → ℝ)
    (Xs : ℕ → Ω → X) (ω : Ω) (u : Pay) :
    share D i v Xs ω u = pooledDiscounts D (fun k =>
      Sublevel.Region.square (if k = i then 1 else 0)) v Xs ω u := by
  funext n
  rw [share, pooledDiscounts, Finset.sum_eq_single i]
  · congr 2
    rw [ite_eq_left rfl, charged, show Sublevel.Region.square
      (1 : C(Fin (D i).d → ℝ, ℝ)) = 1 by ext; simp [Sublevel.Region.square], one_mul]
  · intro k _ hk
    rw [ite_eq_right hk, charged, show Sublevel.Region.square
      (0 : C(Fin (D k).d → ℝ, ℝ)) = 0 by ext; simp [Sublevel.Region.square], zero_mul]
    simp [evidence]
  simp

/-- Test every minimum-loss observable at the champion's exponents. -/
def localBudgets (r : ℝ) := ∀ i, (D i).loss = (D j).loss →
  Sublevel.Bounded (weightedPrior (D i).base (g i)) (D i).W (D i).excess
    ((D j).lam + r⁻¹) ((D j).m - 1)

omit [Fintype X] [Nonempty X] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
theorem pooledDiscounts_nonneg (hg : ∀ i, Cost (D i).base (D i).W (g i))
    (hv : ∀ i, 0 < v i) (Xs : ℕ → Ω → X) (ω : Ω) (u : ℕ → ℝ) (n : ℕ) :
    0 ≤ pooledDiscounts D g v Xs ω u n := by
  refine div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hv i).le ((D i).charged_nonneg (hg i) ..))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le ?_)
  exact setIntegral_nonneg (D i).standing.compact.measurableSet fun w hw =>
    mul_nonneg (exp_pos _).le ((D i).prior.nonneg hw)

/-- Unnormalized evidence relative to one shared denominator scale. -/
def mix (ν : ∀ i, Measure (Fin (D i).d → ℝ)) (v : I → ℝ)
    (Xs : ℕ → Ω → X) (ω : Ω) (u : ℕ → ℝ) (r : ℝ) (n : ℕ) :=
  ∑ i, v i * (D i).part (D j) (ν i) Xs ω u r n

/-- A test of nonnegative price streams that is stable under
finite sums and eventual domination by a constant multiple. Both
summability and the existence of a summable cover over holding
intervals obey these rules. -/
structure PriceTest (I : Type*) [Fintype I] (Q : Pay → Prop) : Prop where
  mono : ∀ {f g : Pay} {A : ℝ}, (∀ n, 0 ≤ f n) → Q g → 0 ≤ A →
    (∀ᶠ n in atTop, f n ≤ A * g n) → Q f
  sum : ∀ f : I → Pay, (∀ i, Q (f i)) → Q (fun n => ∑ i, f i n)

theorem summable_test (I : Type*) [Fintype I] : PriceTest I Summable where
  mono hf hg _ he := compare_series hf (hg.mul_left _) he
  sum _ h := summable_sum fun i _ => h i

variable {Q : Pay → Prop}

/-- Stability under an eventual decomposition into a finite positive
mixture. Only the decomposition may discard initial dates. -/
theorem PriceTest.positive_mix (test : PriceTest I Q) (hv : ∀ i, 0 < v i)
    {d : Pay} (hd : ∀ n, 0 ≤ d n) {f : I → Pay} (hf : ∀ i n, 0 ≤ f i n)
    (he : ∀ᶠ n in atTop, d n = ∑ i, v i * f i n) :
    Q d ↔ ∀ i, Q (f i) := by
  constructor
  · intro h i
    refine test.mono (hf i) h (inv_pos.mpr (hv i)).le ?_
    filter_upwards [he] with n hn
    rw [hn, le_inv_mul_iff₀ (hv i)]
    exact Finset.single_le_sum (f := fun k => v k * f k n)
      (fun k _ => mul_nonneg (hv k).le (hf k n)) (Finset.mem_univ i)
  intro h
  refine test.mono hd (test.sum (fun i n => v i * f i n) ?_) zero_le_one ?_
  · exact fun i => test.mono (fun n => mul_nonneg (hv i).le (hf i n)) (h i) (hv i).le
      (Eventually.of_forall fun _ => le_rfl)
  exact he.mono fun n hn => by rw [hn, one_mul]

omit [Fintype X] [Nonempty X] in
theorem normalizer_pos [Finite X] (Xs : ℕ → Ω → X) (ω : Ω) (u : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    0 < B.normalizer Xs ω u r n :=
  mul_pos (exp_pos _) (B.law.positive (by positivity))

theorem mix_eq (hw : Tame q Xs ω) (hg : ∀ i, Cost (D i).base (D i).W (g i))
    (v : I → ℝ) (u : ℕ → ℝ) (r : ℝ) {n : ℕ} (hn : 0 < n) :
    pooledDiscounts D g v Xs ω u n =
      mix D j (fun i => weightedPrior (D i).base (g i)) v Xs ω u r n /
        mix D j (fun i => (D i).base) v Xs ω u r n := by
  simp only [mix, fun i => (D i).part_base (D j) hw u r hn,
    fun i => (D i).part_charged (D j) hw (hg i) u r hn, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ ((D j).normalizer_pos Xs ω u r n).ne']
  rfl

private theorem mix_bounds (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hj : Optimal (profiles D 1) j)
    (hc : ∀ i, (D i).loss = (D j).loss → (D i).Compatible (D j) r) (hv : ∀ i, 0 < v i) :
    ∃ c > (0 : ℝ), ∃ M : ℝ, ∀ᶠ n in atTop,
      mix D j (fun i => (D i).base) v Xs ω u r n ∈ Icc c M := by
  obtain ⟨c, hp, he⟩ := (D j).positive_part hw hu
  choose M _ hm using fun i =>
    (D i).bounded_part (D j) hw hu (trailing_of_optimal D j hj i) (hc i)
  refine ⟨v j * c, mul_pos (hv j) hp, ∑ i, v i * M i, ?_⟩
  filter_upwards [he, eventually_all.mpr hm] with n hn hn'
  constructor
  · refine (mul_le_mul_of_nonneg_left hn (hv j).le).trans ?_
    exact Finset.single_le_sum (f := fun i => v i * (D i).part (D j) (D i).base Xs ω u r n)
      (fun i _ => mul_nonneg (hv i).le (part_nonneg ..)) (Finset.mem_univ j)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn' i) (hv i).le


/-- Apply any such test to all the individual contributions with the
champion as their common reference. -/
theorem pooled_test (test : PriceTest I Q) (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hj : Optimal (profiles D 1) j)
    (hc : ∀ i, (D i).loss = (D j).loss → (D i).Compatible (D j) r)
    (hg : ∀ i, Cost (D i).base (D i).W (g i)) (hv : ∀ i, 0 < v i) :
    Q (pooledDiscounts D g v Xs ω u) ↔
      ∀ i, Q ((D i).part (D j) (weightedPrior (D i).base (g i)) Xs ω u r) := by
  let ν := fun i => weightedPrior (D i).base (g i)
  let d := pooledDiscounts D g v Xs ω u
  let f := mix D j ν v Xs ω u r
  let z := mix D j (fun i => (D i).base) v Xs ω u r
  have hd : ∀ n, 0 ≤ d n := pooledDiscounts_nonneg D g hg hv Xs ω u
  have hf (n) : 0 ≤ f n :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (part_nonneg ..)
  obtain ⟨c, hp, M, he⟩ := mix_bounds D j hw hu hj hc hv
  have hb : ∀ᶠ n in atTop, f n ≤ M * d n ∧ d n ≤ c⁻¹ * f n := by
    filter_upwards [he, eventually_gt_atTop 0] with n hz hn
    have hz' : 0 < z n := hp.trans_le hz.1
    have he' : d n = f n / z n := mix_eq D j g hw hg v u r hn
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hz.2 (hd n))
      rw [he', mul_div_cancel₀ _ hz'.ne']
    rw [le_inv_mul_iff₀ hp]
    refine le_trans (mul_le_mul_of_nonneg_right hz.1 (hd n)) ?_
    rw [he', mul_div_cancel₀ _ hz'.ne']
  obtain ⟨_, hlow, hupp⟩ := he.exists
  have hM := hp.le.trans (hlow.trans hupp)
  exact Iff.trans (b := Q f)
    ⟨fun h => test.mono hf h hM (hb.mono fun _ hn => hn.1),
      fun h => test.mono hd h (inv_pos.mpr hp).le (hb.mono fun _ hn => hn.2)⟩
        (test.positive_mix hv hf (f := fun i => (D i).part (D j) (ν i) Xs ω u r)
          (fun _ _ => part_nonneg ..) (Eventually.of_forall fun _ => rfl))

/-- Exact summability test from the original local geometry alone.
For arbitrary cost tilts only the finite-mass hypothesis is needed.
A higher-loss basin is unconstrained, even at a smaller RLCT. -/
theorem pooled_iff (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hj : Optimal (profiles D 1) j)
    (hc : ∀ i, (D i).loss = (D j).loss → (D i).Compatible (D j) r)
    (hg : ∀ i, Cost (D i).base (D i).W (g i)) (hv : ∀ i, 0 < v i) :
    Summable (pooledDiscounts D g v Xs ω u) ↔ localBudgets D j g r :=
  (pooled_test D j g (summable_test I) hw hu hj hc hg hv).trans (forall_congr' fun i =>
    (D i).part_iff (D j) hw hu (trailing_of_optimal D j hj i).loss_le (hc i) (hg i).finite)

/-- All four trading characterizations, now with no second volume law. -/
theorem pooled_boundary (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hj : Optimal (profiles D 1) j)
    (hc : ∀ i, (D i).loss = (D j).loss → (D i).Compatible (D j) r)
    (hg : ∀ i, Cost (D i).base (D i).W (g i)) (hv : ∀ i, 0 < v i) :
    Boundary (pooledDiscounts D g v Xs ω u) (¬ localBudgets D j g r) :=
  (Disclosure.boundary_iff (pooledDiscounts_nonneg D g hg hv Xs ω u)).mpr
    (not_congr (pooled_iff D j g hw hu hj hc hg hv))

/-- One stream tests all within-basin squared observables at the
champion's exponents. The criterion applies to data-chosen positive
prior multipliers and adaptive schedules on the very same event. -/
theorem pooled_ideals (f : ∀ i, C(Fin (D i).d → ℝ, ℝ))
    (hw : Tame q Xs ω) (hu : PowerCalendar u r) (hj : Optimal (profiles D 1) j)
    (hc : ∀ i, (D i).loss = (D j).loss → (D i).Compatible (D j) r) (hv : ∀ i, 0 < v i) :
    LogicalInduction.IsLogicalInductorStream worlds reward desks (quotes
      (pooledDiscounts D (fun i => Sublevel.Region.square (f i)) v Xs ω u)) ↔
      ∀ i, (D i).loss = (D j).loss →
        f i ∈ (D i).sublevelRegion.ideal ((D j).lam + r⁻¹) ((D j).m - 1) := by
  have hg := fun i => (D i).sublevelRegion.cost (f i)
  exact (criterion_iff (pooledDiscounts_nonneg D _ hg hv Xs ω u)).trans
    (pooled_iff D j _ hw hu hj hc hg hv)

omit [Fintype X] in
/-- Below the square-root calendar no match of references is needed.
The probability-one event can be chosen before the entire family. -/
theorem pooled_ideals_ae [Finite X] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (D : I → Basin q) (j : I) (f : ∀ i, C(Fin (D i).d → ℝ, ℝ))
      (v : I → ℝ) (u : ℕ → ℝ) (r : ℝ),
      (∀ i, 0 < v i) → PowerCalendar u r → r < 1 / 2 → Optimal (profiles D 1) j →
      (LogicalInduction.IsLogicalInductorStream worlds reward desks (quotes
        (pooledDiscounts D (fun i => Sublevel.Region.square (f i)) v Xs ω u)) ↔
        ∀ i, (D i).loss = (D j).loss →
          f i ∈ (D i).sublevelRegion.ideal ((D j).lam + r⁻¹) ((D j).m - 1)) := by
  let := Fintype.ofFinite X
  filter_upwards [Frequencies.tame hiid] with ω hw D j f v u r hv hu hr hj
  exact pooled_ideals D j f hw hu hj (fun _ _ => .inl hr) hv

end Rati.SLT.Phase.Basin
