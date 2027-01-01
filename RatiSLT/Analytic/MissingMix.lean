/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.MissingIdea
import RatiSLT.Analytic.PathSelection
import RatiSLT.Analytic.Ensemble

/-!
# The Idea That Is Missing when a Posterior Never Settles

Two regions of a model are equally good and predict differently. Then the posterior never settles on
one of them: on almost every stream of data, each of them loses almost all of its share again and
again (`never_settles`). It does not matter how complicated they are, because the learning
coefficient weighs only `log n` against swings of the size `√n`.

`Rati.Market.conversions_refute` says what to make of this: no idea on the list is right. Here one
can also say which better idea is missing, and what it is worth. It is the one of
`Rati.Market.both_wins`.

* **`both_loss`**: the average of the two best predictions is better than both, by the mean of
  `log (cosh (Δ / 2))`. Here `Δ` is the difference of their log likelihoods.
* **`worth_pos_iff`**: this is positive exactly if the two regions predict differently. So such a
  tie always shows that something better is missing.
* **`worth_le`**: the worth is at most an eighth of the variance of `Δ`. The same variance drives
  the swings. So small swings say that the average would help only little.
* **`falls_behind`**: the average beats the whole posterior at this rate on almost every stream. The
  posterior bets that one of the regions is right for the whole stream.

That Bayesian model averaging is not a way of combining models is well known. See Minka, *Bayesian
Model Averaging Is Not Model Combination*.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory ProbabilityTheory Real Set SingularLearningTheory Function Topology
open Rati.SLT.Phase.Stream.LIL
open Rati.Market (log_average log_cosh_nonneg log_cosh_le le_log_cosh)

/-! ### What the average of two ideas is worth -/

namespace Basin

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {q : Measure X}
  [IsProbabilityMeasure q] {P : Measure Ω} {Xs : ℕ → Ω → X} {β : ℝ} (B C : Basin q)

/-- The log likelihood of the average of the two best predictions in `B` and `C`. -/
def both (x : X) : ℝ := log ((B.p B.w₀ x + C.p C.w₀ x) / 2)

/-- What the average is worth per observation, compared with the two regions. -/
def worth : ℝ := ∫ x, log (cosh (B.contrast C x / 2)) ∂q

variable {B C}

omit [IsProbabilityMeasure q] in
theorem both_eq : ∀ᵐ x ∂q, B.both C x =
    (B.reference x + C.reference x) / 2 + log (cosh (B.contrast C x / 2)) := by
  filter_upwards [B.standing.pos, C.standing.pos] with x hb hc
  have h1 := hb _ B.standing.mem
  have h2 := hc _ C.standing.mem
  rw [both, log_average h1 h2, log_div h1.ne' h2.ne']
  rfl

omit [IsProbabilityMeasure q] in
theorem worth_integrable (h₂ : MemLp (B.contrast C) 2 q) :
    Integrable (fun x => log (cosh (B.contrast C x / 2))) q := by
  have hm : Measurable (B.contrast C) := B.measurable_reference.sub C.measurable_reference
  refine (h₂.integrable_sq.div_const 8).mono' (measurable_log.comp (continuous_cosh.measurable.comp
    (hm.div_const 2))).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_of_nonneg (log_cosh_nonneg _)]
  exact log_cosh_le _

omit [IsProbabilityMeasure q] in
/-- **The Missing Idea and Its Worth**: the average of the two best predictions beats the average of
the two regions by exactly `worth` per observation. -/
theorem both_loss (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q) :
    -∫ x, B.both C x ∂q = (B.loss + C.loss) / 2 - B.worth C := by
  have hi : Integrable (fun x => (B.reference x + C.reference x) / 2) q := (hb.add hc).div_const 2
  rw [integral_congr_ae both_eq, integral_add hi (worth_integrable h₂),
    integral_div, integral_add hb hc]
  change _ = (-(∫ x, B.reference x ∂q) + -(∫ x, C.reference x ∂q)) / 2 - B.worth C
  rw [worth]
  ring

omit [IsProbabilityMeasure q] in
/-- The worth is positive exactly if the two regions predict differently. -/
theorem worth_pos_iff (h₂ : MemLp (B.contrast C) 2 q) :
    0 < B.worth C ↔ ¬B.reference =ᵐ[q] C.reference := by
  have h0 : 0 ≤ᵐ[q] fun x => log (cosh (B.contrast C x / 2)) :=
    ae_of_all _ fun x => log_cosh_nonneg _
  have h1 : 0 ≤ B.worth C := integral_nonneg_of_ae h0
  rw [h1.lt_iff_ne', Ne, not_iff_not]
  change (∫ x, log (cosh (B.contrast C x / 2)) ∂q) = 0 ↔ _
  rw [integral_eq_zero_iff_of_nonneg_ae h0 (worth_integrable h₂)]
  refine eventually_congr (ae_of_all _ fun x => ?_)
  rw [Pi.zero_apply, ← sub_eq_zero (a := B.reference x)]
  change _ ↔ B.contrast C x = 0
  constructor
  · intro h
    have h1 := le_log_cosh (B.contrast C x)
    rw [show log (cosh (B.contrast C x / 2)) = 0 from h, div_le_iff₀ (by positivity),
      zero_mul] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
  · intro h
    change log (cosh (B.contrast C x / 2)) = 0
    rw [h]; simp

omit [IsProbabilityMeasure q] in
/-- **The Size of the Swings Bounds the Worth**: if the two regions are equally good, then their
average is worth at most an eighth of the variance that drives the swings between them. -/
theorem worth_le (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q) (ht : B.loss = C.loss) :
    B.worth C ≤ Var[B.contrast C; q] / 8 := by
  have hz : ∫ x, B.contrast C x ∂q = 0 := by rw [B.contrast_mean C hb hc, ht, sub_self]
  rw [variance_of_integral_eq_zero h₂.aemeasurable hz, ← integral_div]
  exact integral_mono (worth_integrable h₂) (h₂.integrable_sq.div_const 8)
    fun x => log_cosh_le _

omit [IsProbabilityMeasure q] in
/-- And it is worth at least this much. -/
theorem le_worth (h₂ : MemLp (B.contrast C) 2 q) :
    ∫ x, B.contrast C x ^ 2 / (8 + B.contrast C x ^ 2) ∂q ≤ B.worth C := by
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (worth_integrable h₂)
    (ae_of_all _ fun x => le_log_cosh _)

/-! ### The posterior never settles -/

theorem log_small (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (radius n)⁻¹ * log (n * β)) atTop (𝓝 0) := by
  have h1 := log_div_sqrt.add ((tendsto_const_nhds (x := log β)).div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  rw [add_zero] at h1
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h1)
  filter_upwards [time_top.eventually_ge_atTop 1, eventually_gt_atTop 0] with n ht hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : √(n : ℝ) ≤ radius n := sqrt_le_sqrt (by nlinarith)
  have h3 : (0 : ℝ) < √n := sqrt_pos.mpr hn'
  rw [log_mul hn'.ne' hβ.ne', norm_mul, norm_of_nonneg (inv_nonneg.mpr (h3.le.trans h2)),
    Function.comp_apply, ← add_div, norm_div, norm_of_nonneg h3.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) h3 h2

theorem charge_small (hβ : 0 < β) (a b c : ℝ) :
    Tendsto (fun n : ℕ => (radius n)⁻¹ * (a * log (n * β) - b * log (log (n * β)) + c))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => log (n * β)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hβ)
  have h1 := (log_small hβ).const_mul (|a| + |b| + |c|)
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [time_top.eventually_ge_atTop 1, eventually_gt_atTop 0,
    ht.eventually_ge_atTop 1] with n h2 hn h3
  have h4 : 0 ≤ radius n := sqrt_nonneg _
  have h5 : |log (log (n * β))| ≤ log (n * β) := by
    rw [abs_of_nonneg (log_nonneg h3)]
    exact (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [norm_mul, norm_of_nonneg (inv_nonneg.mpr h4), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h4)
  have h6 : |a * log (n * β)| = |a| * log (n * β) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ log (n * β))]
  have h7 : |b * log (log (n * β))| ≤ |b| * log (n * β) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have h8 : |c| ≤ |c| * log (n * β) := le_mul_of_one_le_right (abs_nonneg _) h3
  refine (norm_add_le _ _).trans ?_
  have h9 := abs_sub (a * log (n * β)) (b * log (log (n * β)))
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- How complicated a region is counts for too little to settle a tie. -/
theorem center_small (hβ : 0 < β) (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (ht : B.loss = C.loss) {A : Basin q} (ha : Integrable A.reference q) :
    Tendsto (fun n : ℕ => (radius n)⁻¹ *
      (B.anchoredCost A (n * β) - C.anchoredCost A (n * β))) atTop (𝓝 0) := by
  refine (charge_small hβ (B.lam - C.lam) ((B.m : ℝ) - C.m)
    (log C.amplitude - log B.amplitude)).congr' ?_
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * β) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hβ
  filter_upwards [h1.eventually_gt_atTop 1] with n hn
  rw [B.anchoredCost_eq A hb ha hn, C.anchoredCost_eq A hc ha hn]
  unfold profile Profile.basin Profile.realScore
  dsimp
  rw [ht]
  ring

variable [Fintype I] [Nonempty I] {D : I → Basin q}

open Ensemble in
/-- **It Never Settles**: if two regions are equally good and predict differently, then on almost
every stream of data the posterior share of each of them comes as close to `0` as one likes, again
and again. This holds for every temperature, and however complicated the two regions are. -/
theorem never_settles (hiid : IsIIDSample q Xs P) (hβ : 0 < β)
    (hi : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i j, MemLp ((D i).contrast (D j)) 2 q) :
    ∀ᵐ ω ∂P, ∀ i j, (D i).loss = (D j).loss → ¬(D i).reference =ᵐ[q] (D j).reference →
      ∀ A, ∃ᶠ n in atTop, Ensemble.law D β Xs n ω j ≤ exp (-A) := by
  obtain ⟨a⟩ := ‹Nonempty I›
  have : Nonempty I := ⟨a⟩
  filter_upwards [sample_law (D a) D hiid fun i => h₂ i a] with ω H i j ht hne A
  have hr : Tendsto (fun n : ℕ => (radius n)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' atTop ?_
      (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    filter_upwards [time_top.eventually_ge_atTop 1] with n hn
    exact sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < radius n := by
    filter_upwards [time_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h1 h2
    exact radius_pos h2 h1
  have hs : Scale (fun _ => β) (fun n => (radius n)⁻¹) 0 β := by
    refine ⟨tendsto_natCast_atTop_atTop.atTop_mul_const hβ, hr,
      (tendsto_const_nhds (x := β)).congr' ?_⟩
    filter_upwards [hpos] with n hn
    field_simp
  have hσ : 0 < √Var[(D j).contrast (D i); q] := by
    refine sqrt_pos.mpr (lt_of_le_of_ne (variance_nonneg _ _) fun h0 => hne ?_)
    have h1 := ae_eq_integral_of_variance_eq_zero (h₂ j i) h0.symm
    rw [(D j).contrast_mean (D i) (hi j) (hi i), ht, sub_self] at h1
    filter_upwards [h1] with x hx
    exact (sub_eq_zero.mp hx).symm
  obtain ⟨z, hz, hz'⟩ := (ref_projection (D a) D (fun i => h₂ i a) j i
    (s := -√Var[(D j).contrast (D i); q])).mpr (by rw [abs_neg, abs_of_pos hσ])
  obtain ⟨φ, hφ, hlim⟩ := H.trace.reach z hz
  have hgap := H.gap_at (i := i) (j := j) (r := 0) (v := 0) hs (hpos.mono fun n hn =>
    inv_pos.mpr hn) hφ hlim ⟨-(β * √Var[(D j).contrast (D i); q] / 2), by
      rw [hz']; nlinarith [mul_pos hβ hσ], ?_⟩
  · have hev := hgap.eventually_ge_atTop A
    refine (hφ.tendsto_atTop.frequently (p := fun n => Ensemble.law D β Xs n ω j ≤ exp (-A)))
      (hev.mono fun k hk => ?_).frequently
    refine (posterior_le_odds _ j i).trans (exp_le_exp.mpr ?_)
    simp only [chargedEnergy, Pi.zero_apply, add_zero] at hk
    change (D i).energy β Xs (φ k, ω) - (D j).energy β Xs (φ k, ω) ≤ -A
    linarith
  · have h1 := center_small (A := D a) hβ (hi j) (hi i) ht.symm (hi a)
    filter_upwards [h1.eventually_const_le (show -(β * √Var[(D j).contrast (D i); q] / 2) < 0 by
      linarith [mul_pos hβ hσ])] with n hn
    simp only [scaledCenter, Pi.zero_apply, add_zero, sub_zero]
    rw [← mul_sub]
    exact hn

/-! ### How far it falls behind -/

omit [IsProbabilityMeasure q] [Fintype I] [Nonempty I] in
theorem average_tendsto {g : X → ℝ} (hiid : IsIIDSample q Xs P) (hm : Measurable g)
    (hg : Integrable g q) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, g (Xs k ω)) / n) atTop
      (𝓝 (∫ x, g x ∂q)) := by
  have h₀ := hiid.measurePreserving 0
  have hd : ∀ i, IdentDistrib (g ∘ Xs i) (g ∘ Xs 0) P P :=
    fun i => (show IdentDistrib (Xs i) (Xs 0) P P from
      ⟨(hiid.measurePreserving i).measurable.aemeasurable, h₀.measurable.aemeasurable,
        (hiid.measurePreserving i).map_eq.trans h₀.map_eq.symm⟩).comp hm
  have hs := strong_law_ae_real (fun i => g ∘ Xs i) (h₀.integrable_comp_of_integrable hg)
    (fun _ _ h => (hiid.indep.indepFun h).comp hm hm) hd
  have he : (∫ ω, g (Xs 0 ω) ∂P) = ∫ x, g x ∂q :=
    (integral_map h₀.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ x, g x ∂μ) h₀.map_eq)
  filter_upwards [hs] with ω hω
  dsimp only [Function.comp_def] at hω
  rwa [he] at hω

open Ensemble in
/-- Per observation, the posterior as a whole predicts as well as its best region. -/
theorem pooled_div (hiid : IsIIDSample q Xs P) (hβ : 0 < β)
    (hi : ∀ i, Integrable (D i).reference q) {i : I} (hmin : ∀ k, (D i).loss ≤ (D k).loss) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => pooled D β Xs n ω / n) atTop (𝓝 (β * (D i).loss)) := by
  filter_upwards [ae_all_iff.mpr fun k => per_sample (D k) hiid (hi k) hβ] with ω h
  have hc : Tendsto (fun n : ℕ => log (Fintype.card I) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hm : ∀ᶠ n : ℕ in atTop, ∀ k, (a + β * (D i).loss) / 2 < (D k).energy β Xs (n, ω) / n :=
      eventually_all.mpr fun k => (h k).eventually_const_lt (by
        nlinarith [mul_le_mul_of_nonneg_left (hmin k) hβ.le])
    filter_upwards [hm, hc.eventually_lt_const (show 0 < (β * (D i).loss - a) / 2 by linarith),
      eventually_gt_atTop 0] with n h1 h2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨m, hm⟩ := exists_leader (energies D β Xs (n, ω))
    have h3 := div_le_div_of_nonneg_right hm.bound hn'.le
    rw [add_div] at h3
    have h4 : (a + β * (D i).loss) / 2 < energies D β Xs (n, ω) m / n := h1 m
    change a < totalEnergy (energies D β Xs (n, ω)) / n
    linarith
  · filter_upwards [(h i).eventually_lt_const ha, eventually_gt_atTop 0] with n h1 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_le_div_of_nonneg_right (totalEnergy_le (energies D β Xs (n, ω)) i)
      hn'.le).trans_lt h1

open Ensemble in
/-- **It Falls Behind the Average**: let two regions be equally good, and no region better. Then on
almost every stream of data, the average of their two best predictions beats the whole posterior by
`worth` per observation. -/
theorem falls_behind (hiid : IsIIDSample q Xs P) (hi : ∀ i, Integrable (D i).reference q)
    {i j : I} (h₂ : MemLp ((D i).contrast (D j)) 2 q) (hmin : ∀ k, (D i).loss ≤ (D k).loss)
    (ht : (D i).loss = (D j).loss) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (pooled D 1 Xs n ω +
      ∑ k ∈ Finset.range n, (D i).both (D j) (Xs k ω)) / n) atTop (𝓝 ((D i).worth (D j))) := by
  have hm : Measurable ((D i).both (D j)) := by
    have h1 (B : Basin q) : Measurable (B.p B.w₀) :=
      B.standing.measurable.comp measurable_prodMk_left
    exact measurable_log.comp (((h1 _).add (h1 _)).div_const 2)
  have hint : Integrable ((D i).both (D j)) q :=
    ((((hi i).add (hi j)).div_const 2).add (worth_integrable h₂)).congr
      (both_eq.mono fun x hx => hx.symm)
  filter_upwards [pooled_div (D := D) hiid one_pos hi hmin, average_tendsto hiid hm hint]
    with ω h1 h2
  have h3 := h1.add h2
  have h4 := both_loss (hi i) (hi j) h₂
  rw [show 1 * (D i).loss + ∫ x, (D i).both (D j) x ∂q = (D i).worth (D j) by
    rw [← ht] at h4; linarith] at h3
  exact h3.congr fun n => (add_div _ _ _).symm

end Basin

end Rati.SLT.Phase
