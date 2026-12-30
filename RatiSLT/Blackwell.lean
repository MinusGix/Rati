/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DataProcessing
import RatiSLT.Finite
import RatiSLT.Sublevel
import RatiSLT.Phase.Exchangeability
import SLT.VolumeScaling.Comparison

/-!
# Blackwell comparison of singular learning exponents

In a realizable experiment, postprocessing can only shrink the loss. Thus it
enlarges every sublevel set. A sufficient statistic admits a reconstruction
channel, so the comparison holds in both directions.

The strict comparison has two operational forms. Failure of a common
inverse moment detects a strict drop of the learning coefficient. The
fraction of coarse fits passing the finer test detects every change,
including a pure change of multiplicity. A polynomial refinement rate
can make this fraction summable precisely for a strict power drop.
-/

namespace Rati.SLT

open Rati.Learning SingularLearningTheory MeasureTheory

variable {X Y : Type*} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable {d : ℕ} {K : Channel (Fin d → ℝ) X ℝ} {L : Channel (Fin d → ℝ) Y ℝ}
  {w₀ w : Fin d → ℝ} {μ : Measure (Fin d → ℝ)} {W : Set (Fin d → ℝ)}

/-- SLT excess loss with the observation law at the reference parameter as data. -/
noncomputable def experimentLoss (K : Channel (Fin d → ℝ) X ℝ) (w₀ : Fin d → ℝ) :=
  excessLoss (K w₀).toPMF.toMeasure (fun v => (K v).prob) w₀

theorem experimentLoss_eq_klDiv (h : AbsCont (K w₀) (K w)) :
    experimentLoss K w₀ w = klDiv (K w₀) (K w) := by
  rw [experimentLoss, excessLoss_eq_klDiv_sub _ K.kernel (AbsCont.refl _) h,
    (klDiv_eq_zero_iff (AbsCont.refl _)).mpr rfl, sub_zero]

theorem experimentLoss_le_of_blackwellDominates (hKL : K.BlackwellDominates L)
    (h : AbsCont (K w₀) (K w)) :
    experimentLoss L w₀ w ≤ experimentLoss K w₀ w := by
  obtain ⟨G, rfl⟩ := hKL
  rw [experimentLoss_eq_klDiv h, experimentLoss_eq_klDiv (K := G.comp K) (h.bind G)]
  exact G.klDiv_bind_le _ _ h

/-- Garbling can only lower the learning coefficient. At equal coefficients
it can only increase multiplicity. Both exponents must exist for this comparison. -/
theorem exponents_le_of_blackwellDominates {lamK mK lamL mL : ℝ}
    (hKL : K.BlackwellDominates L) (h : ∀ v ∈ W, AbsCont (K w₀) (K v))
    (hK : HasLLCExponentsOn μ W (experimentLoss K w₀) lamK mK)
    (hL : HasLLCExponentsOn μ W (experimentLoss L w₀) lamL mL) :
    lamL < lamK ∨ (lamL = lamK ∧ mK ≤ mL) :=
  hK.lex_le_of_dominated hL zero_lt_one fun v hv => by
    rw [one_mul]
    exact experimentLoss_le_of_blackwellDominates hKL (h v hv)

/-- A statistic is sufficient here if a parameter-independent channel recovers
the original laws. Recovery is needed only on the parameter region being studied
and at the reference point. The statistic itself may be randomized. -/
theorem hasLLCExponentsOn_iff_of_sufficient {lam m : ℝ}
    (S : Channel X Y ℝ) (R : Channel Y X ℝ)
    (recover : ∀ v ∈ insert w₀ W, (R.comp (S.comp K)) v = K v)
    (h : ∀ v ∈ W, AbsCont (K w₀) (K v)) :
    HasLLCExponentsOn μ W (experimentLoss K w₀) lam m ↔
    HasLLCExponentsOn μ W (experimentLoss (S.comp K) w₀) lam m := by
  have reprocess : (S.comp K).BlackwellDominates (R.comp (S.comp K)) := ⟨R, rfl⟩
  have leKS : ∀ v ∈ W, experimentLoss K w₀ v ≤ 1 * experimentLoss (S.comp K) w₀ v := by
    intro v hv
    have hle := experimentLoss_le_of_blackwellDominates reprocess ((h v hv).bind S)
    have hr : AbsCont ((R.comp (S.comp K)) w₀) ((R.comp (S.comp K)) v) :=
      ((h v hv).bind S).bind R
    rw [experimentLoss_eq_klDiv hr, recover w₀ (Set.mem_insert _ _),
      recover v (Set.mem_insert_of_mem _ hv)] at hle
    rwa [one_mul, experimentLoss_eq_klDiv (h v hv)]
  have leSK : ∀ v ∈ W, experimentLoss (S.comp K) w₀ v ≤ 1 * experimentLoss K w₀ v := by
    intro v hv
    rw [one_mul]
    exact experimentLoss_le_of_blackwellDominates ⟨S, rfl⟩ (h v hv)
  exact ⟨fun hK => hK.of_mutually_dominated zero_lt_one zero_lt_one leKS leSK,
    fun hS => hS.of_mutually_dominated zero_lt_one zero_lt_one leSK leKS⟩

/-- Blackwell equivalence transfers existence and the exact pair of exponents.
Support containment is required only for the original experiment. -/
theorem hasLLCExponentsOn_iff_of_blackwellEquiv {lam m : ℝ}
    (hKL : K.BlackwellDominates L) (hLK : L.BlackwellDominates K)
    (h : ∀ v ∈ W, AbsCont (K w₀) (K v)) :
    HasLLCExponentsOn μ W (experimentLoss K w₀) lam m ↔
    HasLLCExponentsOn μ W (experimentLoss L w₀) lam m := by
  obtain ⟨S, rfl⟩ := hKL
  obtain ⟨R, hR⟩ := hLK
  exact hasLLCExponentsOn_iff_of_sufficient S R (fun v _ => by rw [hR]) h

noncomputable section

open Filter Asymptotics Real Set Topology
open scoped ENNReal

/-! ## Comparison at finite resolution -/

theorem bill_le_of_blackwellDominates (hKL : K.BlackwellDominates L)
    (h : ∀ v ∈ W, AbsCont (K w₀) (K v)) (hf : μ W ≠ ⊤) (s t : ℝ) (N : ℕ) :
    Sublevel.bill μ W (experimentLoss K w₀) s t N ≤
      Sublevel.bill μ W (experimentLoss L w₀) s t N :=
  Sublevel.bill_mono hf (fun v hv => experimentLoss_le_of_blackwellDominates hKL (h v hv)) _ _ _

theorem ideal_le_of_blackwellDominates (hKL : K.BlackwellDominates L)
    (h : ∀ v ∈ W, AbsCont (K w₀) (K v))
    (R : Sublevel.Region μ W (experimentLoss K w₀))
    (T : Sublevel.Region μ W (experimentLoss L w₀)) (s t : ℝ) :
    T.ideal s t ≤ R.ideal s t :=
  R.inclusion T (fun v hv => experimentLoss_le_of_blackwellDominates hKL (h v hv)) _ _

theorem ideal_eq_of_blackwellEquiv (hKL : K.BlackwellDominates L)
    (hLK : L.BlackwellDominates K) (h : ∀ v ∈ W, AbsCont (K w₀) (K v))
    (R : Sublevel.Region μ W (experimentLoss K w₀))
    (T : Sublevel.Region μ W (experimentLoss L w₀)) (s t : ℝ) :
    T.ideal s t = R.ideal s t := by
  refine le_antisymm (ideal_le_of_blackwellDominates hKL h R T s t)
    (ideal_le_of_blackwellDominates hLK ?_ T R s t)
  obtain ⟨G, rfl⟩ := hKL
  exact fun v hv => (h v hv).bind G

namespace Sublevel

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {S : Set Z}
  {F G : Z → ℝ} {l m l' m' r : ℝ}

/-- The fraction of fits at resolution ε which also pass the refined
test. A zero denominator gives zero. -/
def retention (ν : Measure Z) (S : Set Z) (F G : Z → ℝ) (ε : ℝ) :=
  sublevelVol ν S F ε / sublevelVol ν S G ε

theorem retention_nonneg (ν : Measure Z) (S : Set Z) (F G : Z → ℝ) (ε : ℝ) :
    0 ≤ retention ν S F G ε :=
  div_nonneg (sublevelVol_nonneg _ _ _ _) (sublevelVol_nonneg _ _ _ _)

theorem retention_le (hf : ν S ≠ ⊤) (h : ∀ x ∈ S, G x ≤ F x) (ε : ℝ) :
    retention ν S F G ε ≤ 1 := by
  have hu : sublevelVol ν S F ε ≤ sublevelVol ν S G ε :=
    ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_left hf)
      (measure_mono fun x hx => ⟨hx.1, (h x hx.1).trans hx.2⟩)
  exact div_le_one_of_le₀ hu (sublevelVol_nonneg _ _ _ _)

/-- The hard and soft likelihood tests incur the same order of
refinement cost, even along an irregular diverging precision scale. -/
theorem soft_rate (hF : Disclosure.Volume ν S F l m)
    (hG : Disclosure.Volume ν S G l' m') :
    (fun u => laplaceIntegral ν S F u / laplaceIntegral ν S G u) =Θ[atTop]
      (fun u : ℝ => retention ν S F G u⁻¹) := by
  have hu {H : Z → ℝ} {a b : ℝ} (h : Disclosure.Volume ν S H a b) :
      laplaceIntegral ν S H =Θ[atTop] fun u : ℝ => sublevelVol ν S H u⁻¹ := by
    have hp := h.law.laplace_isTheta h.measurable.aemeasurable
      ((ae_restrict_mem h.region).mono h.nonneg) h.finite
    refine (hp.trans_eventuallyEq ?_).trans
      (h.law.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).symm
    filter_upwards [eventually_gt_atTop 0] with u hu
    exact laplaceScale_eq_llcScale_inv hu
  exact (hu hF).div (hu hG)

/-- On the power calendar, day n retains the fraction of coarse
fits at tolerance 1/n^r which also meet the finer specification. -/
def discount (ν : Measure Z) (S : Set Z) (F G : Z → ℝ) (r : ℝ) (n : ℕ) :=
  retention ν S F G ((n : ℝ) ^ r)⁻¹

variable (hF : HasLLCExponentsOn ν S F l m) (hG : HasLLCExponentsOn ν S G l' m')

include hF hG

theorem rate (hr : 0 < r) :
    discount ν S F G r =Θ[atTop] Phase.powerLog (r * (l' - l)) (m - m') := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have ht := (hF.div hG).comp_tendsto (tendsto_inv_atTop_nhdsGT_zero.comp hn)
  refine (isTheta_const_mul_right (rpow_pos_of_pos hr (m - m')).ne').mp
    (ht.trans_eventuallyEq ?_)
  filter_upwards [eventually_gt_atTop 1] with n hu
  have hp : (1 : ℝ) < n := by exact_mod_cast hu
  have hv := one_pos.trans hp
  have hd := one_lt_rpow hp hr
  simp only [Function.comp_apply, Phase.powerLog]
  rw [← laplaceScale_eq_llcScale_inv (one_pos.trans hd),
    ← laplaceScale_eq_llcScale_inv (one_pos.trans hd), laplaceScale, laplaceScale,
    mul_div_mul_comm, ← rpow_sub (one_pos.trans hd), ← rpow_sub (log_pos hd),
    show -l - -l' = l' - l by ring, sub_sub_sub_cancel_right, ← rpow_mul hv.le,
    log_rpow hv, Real.mul_rpow hr.le (log_pos hp).le]
  ring

theorem vanishes_iff (hr : 0 < r) :
    Tendsto (discount ν S F G r) atTop (𝓝 0) ↔ l' < l ∨ l' = l ∧ m < m' := by
  have he : r * (l' - l) < 0 ↔ l' < l := by rw [mul_sub, sub_neg, mul_lt_mul_iff_right₀ hr]
  rw [(rate hF hG hr).tendsto_zero_iff, Phase.powerLog_zero_iff, he,
    mul_eq_zero, or_iff_right hr.ne', sub_eq_zero, sub_neg]

theorem retention_market (hr : 0 < r) :
    Disclosure.Boundary (discount ν S F G r) (Disclosure.Pays r l' m' l m) := by
  have hn : ∀ n, 0 ≤ discount ν S F G r n := fun _ => retention_nonneg ..
  rw [Disclosure.boundary_iff hn, (rate hF hG hr).summable_iff_nat]
  exact Disclosure.profile_pays_iff _ _ _ _ _


/-- The power drop can be detected without knowing the multiplicities.
Some polynomial schedule makes the refinement discounts summable.
This is the actual logical-inductor criterion for the next-claim desks. -/
theorem strict_iff :
    l' < l ↔ ∃ r > (0 : ℝ), LogicalInduction.IsLogicalInductorStream
      Disclosure.worlds Disclosure.reward Disclosure.desks
      (Disclosure.quotes (discount ν S F G r)) := by
  have hc (r) (hr : 0 < r) := (retention_market hF hG hr).criterion (fun _ => retention_nonneg ..)
  constructor
  · intro hl
    have hp := sub_pos.mpr hl
    have hr : 0 < 2 / (l - l') := by positivity
    refine ⟨_, hr, (hc _ hr).mpr ?_⟩
    rw [Disclosure.Pays, div_mul_cancel₀ _ hp.ne']
    norm_num
  rintro ⟨r, hr, hs⟩
  exact lt_of_not_ge fun h => (hc r hr).mp hs
    (.inl (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr h)) one_pos))

/-- Even a vanishing fraction can pay at *every* polynomial
calendar. This characterizes pure multiplicity gain. -/
theorem log_iff :
    l' = l ∧ m < m' ↔ Tendsto (discount ν S F G 1) atTop (𝓝 0) ∧
      ∀ r > (0 : ℝ), Disclosure.Settled (discount ν S F G r) (fun _ => 1) := by
  rw [vanishes_iff hF hG one_pos]
  constructor
  · rintro ⟨he, hm⟩
    exact ⟨.inr ⟨he, hm⟩, fun _ hr => (retention_market hF hG hr).buy.mpr
      (.inl (by rw [he, sub_self, mul_zero]; exact one_pos))⟩
  rintro ⟨h, hh⟩
  refine h.resolve_left fun he => ?_
  obtain ⟨r, hr, hs⟩ := (strict_iff hF hG).mp he
  exact (retention_market hF hG hr).criterion (fun _ => retention_nonneg ..) |>.mp hs <|
    (retention_market hF hG hr).buy.mp (hh r hr)

/-- With arbitrary multiplicities, a strict drop still has an
open interval of separating inverse powers. -/
theorem strict_iff_moments (hf : ν S ≠ ⊤) (h₀ : 0 ≤ l') (hm : Measurable F) (hn : Measurable G) :
    l' < l ↔ ∃ a b : ℝ, 0 < a ∧ a < b ∧ Moment ν S F b ∧ ¬ Moment ν S G a := by
  constructor
  · intro hl
    obtain ⟨a, ha, ha'⟩ := exists_between hl
    obtain ⟨b, hb, hb'⟩ := exists_between ha'
    refine ⟨a, b, h₀.trans_lt ha, hb, ?_, ?_⟩
    · rw [moment_iff hf hm (h₀.trans_lt (ha.trans hb)), threshold hF]
      exact .inl hb'
    rw [moment_iff hf hn (h₀.trans_lt ha), threshold hG]
    exact fun e => e.elim ha.not_gt fun h => ha.ne' h.1
  rintro ⟨a, b, ha, hb, hc, hd⟩
  rw [moment_iff hf hm (ha.trans hb), threshold hF] at hc
  rw [moment_iff hf hn ha, threshold hG] at hd
  exact lt_of_le_of_lt (le_of_not_gt fun h => hd (.inl h))
    (hb.trans_le (hc.elim le_of_lt fun h => h.1.le))

/-- Logarithmic refinement detects even a change of multiplicity
at a shared learning coefficient, using just the constant observable. -/
theorem separation_iff [TopologicalSpace Z] [T2Space Z] [OpensMeasurableSpace Z]
    (R : Region ν S F) (T : Region ν S G) :
    l' < l ∨ l' = l ∧ m < m' ↔ ∃ s t, R.ideal s t = ⊤ ∧ T.ideal s t ≠ ⊤ := by
  constructor
  · intro h
    refine ⟨l', m', ?_⟩
    rw [R.top_threshold hF, ne_eq, T.top_threshold hG]
    exact ⟨h, by simp⟩
  rintro ⟨s, t, hs, ht⟩
  rw [R.top_threshold hF] at hs
  rw [ne_eq, T.top_threshold hG] at ht
  have hv := le_of_not_gt fun h => ht (.inl h)
  rcases hs with hl|⟨rfl, hm⟩
  · exact .inl (hv.trans_lt hl)
  rcases hv.eq_or_lt with he|he
  · exact .inr ⟨he, hm.trans_le (le_of_not_gt fun h => ht (.inr ⟨he.symm, h⟩))⟩
  exact .inl he

end Sublevel

/-- A strict Blackwell drop has a sharp operational distinction.
The hard-test discounts are valid prices at every date. Strict power
loss permits a safe polynomial calendar. Pure multiplicity gain means
vanishing discounts yet unbounded one-share profit at every power. -/
theorem blackwell_refinement {l m a b : ℝ} (hKL : K.BlackwellDominates L)
    (h : ∀ v ∈ W, AbsCont (K w₀) (K v)) (hf : μ W ≠ ⊤)
    (hK : HasLLCExponentsOn μ W (experimentLoss K w₀) l m)
    (hL : HasLLCExponentsOn μ W (experimentLoss L w₀) a b) :
    let d := Sublevel.discount μ W (experimentLoss K w₀) (experimentLoss L w₀)
    (∀ r n, d r n ∈ Icc (0 : ℝ) 1) ∧
    (a < l ↔ ∃ r > (0 : ℝ), LogicalInduction.IsLogicalInductorStream Disclosure.worlds
      Disclosure.reward Disclosure.desks (Disclosure.quotes (d r))) ∧
    (a = l ∧ m < b ↔ Tendsto (d 1) atTop (𝓝 0) ∧
      ∀ r > (0 : ℝ), Disclosure.Settled (d r) (fun _ => 1)) :=
  ⟨fun _ _ => ⟨Sublevel.retention_nonneg .., Sublevel.retention_le hf
      (fun v hv => experimentLoss_le_of_blackwellDominates hKL (h v hv)) _⟩,
    Sublevel.strict_iff hK hL, Sublevel.log_iff hK hL⟩

end
end Rati.SLT
