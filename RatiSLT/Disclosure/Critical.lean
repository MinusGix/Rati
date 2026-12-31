/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Disclosure.Schedule

/-!
# Incompatible references at the square-root scale

At effective sample size proportional to √n, empirical fit differences
across optimal laws are tight, but need not be bounded along one path.
The instantaneous prices can therefore differ from a population curve by
unbounded factors. The exact test for *all portfolios* still survives.

First establish a simultaneous summability theorem for every pair of
power and log orders, up to exponentials of blockwise count errors.
A maximal inequality then permits choices of the review calendar after
observing the data. Both arguments work without a volume law for the
numerator. Finally apply the comparison to the real pooled likelihoods.
-/

noncomputable section
namespace Rati.SLT

open MeasureTheory Filter Real Set SingularLearningTheory Phase Disclosure
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A countable set of rational cuts and one possible maximal
element suffice even if P is neither measurable nor monotone. -/
private theorem simultaneous (A : ℝ → Prop) (Q : ℝ → Ω → Prop)
    (h : ∀ s, A s → ∀ᵐ ω ∂P, Q s ω)
    (hm : ∀ {s t ω}, s < t → A t → Q t ω → Q s ω) :
    ∀ᵐ ω ∂P, ∀ s, A s → Q s ω := by
  have hu (q : ℚ) : ∀ᵐ ω ∂P, (∃ t, (q : ℝ) < t ∧ A t) → ∀ s < (q : ℝ), Q s ω := by
    by_cases hx : ∃ t, (q : ℝ) < t ∧ A t
    · obtain ⟨t, ht, ha⟩ := hx
      filter_upwards [h t ha] with ω hw _ s hs
      exact hm (hs.trans ht) ha hw
    exact Eventually.of_forall fun _ hh => (hx hh).elim
  have ht : ∀ᵐ ω ∂P, ∀ s, A s → (∀ t, A t → t ≤ s) → Q s ω := by
    by_cases hx : ∃ s, A s ∧ ∀ t, A t → t ≤ s
    · obtain ⟨s, hs, ha⟩ := hx
      filter_upwards [h s hs] with ω hw t ht hh
      rwa [le_antisymm (ha t ht) (hh s hs)]
    exact Eventually.of_forall fun _ s hs hh => (hx ⟨s, hs, hh⟩).elim
  filter_upwards [ae_all_iff.mpr hu, ht] with ω hw hω s hs
  by_cases hx : ∀ t, A t → t ≤ s
  · exact hω s hs hx
  push Not at hx
  obtain ⟨t, ha, ht⟩ := hx
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ht
  exact hw q ⟨t, hq', ha⟩ s hq

/-- Simultaneous transfer over power and log orders, including
a possibly attained endpoint in both coordinates. -/
theorem Sublevel.simultaneous_lex (A : ℝ → ℝ → Prop) (Q : ℝ → ℝ → Ω → Prop)
    (h : ∀ s t, A s t → ∀ᵐ ω ∂P, Q s t ω)
    (hm : ∀ {a b s t ω}, a < s ∨ a = s ∧ t ≤ b → Q s t ω → Q a b ω) :
    ∀ᵐ ω ∂P, ∀ s t, A s t → Q s t ω := by
  have he (s : ℝ) : ∀ᵐ ω ∂P, ∀ t, A s t → Q s t ω := by
    have h' := simultaneous (P := P) (fun t => A s (-t)) (fun t => Q s (-t))
      (fun t => h s (-t)) (fun h _ => hm (.inr ⟨rfl, (neg_lt_neg h).le⟩))
    filter_upwards [h'] with ω hw t ht
    simpa using hw (-t) (by simpa using ht)
  have h' := simultaneous (P := P) (fun s => ∃ t, A s t)
    (fun s ω => ∀ t, A s t → Q s t ω) (fun s _ => he s) (by
      rintro a s ω ha ⟨t, ht⟩ hs b _
      exact hm (.inl ha) (hs t ht))
  exact h'.mono fun _ hw s t ht => hw s ⟨t, ht⟩ t ht

namespace Sublevel.Data

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {S : Set X} {K : X → ℝ}
  {D : ℕ → Ω → ℝ} {a b s t : ℝ}

/-- The two sides needed for a noisy comparison. Kept separate so
that the exponent can be chosen after the path is known. -/
def Preserves (ν : Measure X) (S : Set X) (K : X → ℝ) (z : Pay) :=
  ∀ s t, ∀ a > (0 : ℝ),
    (Bounded ν S K s t → Summable (fun k =>
      exp (z k) * (weight s t k * laplaceIntegral ν S K (a * exp k)))) ∧
    (Summable (fun k => exp (-z k) * (weight s t k * laplaceIntegral ν S K (a * exp k))) →
      Bounded ν S K s t)

private theorem term_mono (h : Data ν S K) {z : Pay} (hz : ∀ k, 0 ≤ z k)
    {c d : ℝ} (hcd : c < s ∨ c = s ∧ t ≤ d) (ha : 0 < a) (hb : a ≤ b)
    (hs : Summable (fun k => z k * (weight s t k * laplaceIntegral ν S K (a * exp k)))) :
    Summable (fun k => z k * (weight c d k * laplaceIntegral ν S K (b * exp k))) := by
  refine Basin.compare_series
    (fun k => mul_nonneg (hz k) (mul_nonneg (weight_nonneg ..) (laplace_ge ..))) hs ?_
  filter_upwards [weight_le hcd] with k hk
  exact mul_le_mul_of_nonneg_left (mul_le_mul hk (decreasing h.region h.finite h.measurable
    h.nonneg (by positivity) (mul_le_mul_of_nonneg_right hb (exp_pos _).le)) (laplace_ge ..)
      (weight_nonneg ..)) (hz k)

/-- Even if some blocks are missed entirely, observing a finite total
can certify finiteness of the underlying sublevel budget. -/
def Recovers (ν : Measure X) (S : Set X) (K : X → ℝ) (z : Pay) :=
  ∀ s t, ∀ a > (0 : ℝ),
    Summable (fun k => z k * (weight s t k * laplaceIntegral ν S K (a * exp k))) →
      Bounded ν S K s t

/-- Pass from deterministic weights, one sequence at a time, to one
event for every choice of exponents and dilation on a fixed geometry. -/
theorem recovers_ae (h : Data ν S K) {z : Ω → Pay} (hz : ∀ ω k, 0 ≤ z ω k)
    (hd : ∀ w : Pay, (∀ k, 0 ≤ w k) → ¬Summable w →
      ∀ᵐ ω ∂P, ¬Summable (fun k => z ω k * w k)) :
    ∀ᵐ ω ∂P, Recovers ν S K (z ω) := by
  let R (a s t : ℝ) (ω : Ω) := Summable (fun k => z ω k *
    (weight s t k * laplaceIntegral ν S K (a * exp k)))
  have hlo (a : ℝ) (ha : 0 < a) : ∀ᵐ ω ∂P, ∀ s t, R a s t ω → Bounded ν S K s t := by
    have he : ∀ᵐ ω ∂P, ∀ s t, ¬Bounded ν S K (-s) (-t) → ¬ R a (-s) (-t) ω := by
      refine simultaneous_lex _ _ (fun s t hs => ?_) ?_
      · exact hd _ (fun _ => mul_nonneg (weight_nonneg ..) (laplace_ge ..))
          (mt (h.soft_iff ha (-s) (-t)).mp hs)
      intro u v s t ω hu hn ht
      apply hn
      exact h.term_mono (hz ω)
        (hu.imp neg_lt_neg fun e => ⟨congrArg Neg.neg e.1.symm, neg_le_neg e.2⟩) ha le_rfl ht
    filter_upwards [he] with ω hw s t
    exact not_imp_not.mp (by simpa using hw (-s) (-t))
  filter_upwards [ae_all_iff.mpr fun n : ℕ => hlo (n+1) (by positivity)] with ω hl s t a ha hs
  obtain ⟨m, hm⟩ := exists_nat_gt a
  apply hl m s t
  exact h.term_mono (hz ω) (.inr ⟨rfl, le_rfl⟩) ha (by linarith) hs

variable [IsProbabilityMeasure P]

/-- No exceptional set for a choice of orders, numerator scale,
or date within a block. The indexing of the block endpoints is fixed.
No independence across blocks is needed. -/
theorem preserves_ae (h : Data ν S K) (hd : Noise P D) (τ : ℕ → ℕ) :
    ∀ᵐ ω ∂P, Preserves ν S K (fun k => 1 / 4 * D (τ k) ω) := by
  let Q (a s t : ℝ) (ω : Ω) := Summable (fun k => exp (1 / 4 * D (τ k) ω) *
    (weight s t k * laplaceIntegral ν S K (a * exp k)))
  have hup (a : ℝ) (ha : 0 < a) : ∀ᵐ ω ∂P, ∀ s t, Bounded ν S K s t → Q a s t ω := by
    refine simultaneous_lex _ _ (fun s t hs => ?_) fun {_ _ _ _ ω} hl =>
      h.term_mono (z := fun k => exp (1 / 4 * D (τ k) ω)) (fun _ => (exp_pos _).le) hl ha le_rfl
    exact hd.ae_summable_on τ (by norm_num) (by norm_num)
      (fun _ => mul_nonneg (weight_nonneg ..) (laplace_ge ..)) ((h.soft_iff ha s t).mpr hs)
  have hlo := h.recovers_ae (P := P) (z := fun ω k => exp (-(1 / 4 * D (τ k) ω)))
    (fun _ _ => (exp_pos _).le) (fun _ => hd.ae_diverges_on τ (by norm_num))
  filter_upwards [ae_all_iff.mpr fun n : ℕ => hup ((n+1:ℝ)⁻¹) (by positivity),
    hlo] with ω hu hl s t a ha
  obtain ⟨n, hn⟩ := exists_nat_gt a⁻¹
  refine ⟨fun hs => ?_, hl s t a ha⟩
  exact h.term_mono (z := fun k => exp (1 / 4 * D (τ k) ω)) (fun _ => (exp_pos _).le)
    (.inr ⟨rfl, le_rfl⟩) (by positivity)
    (inv_le_comm₀ (by positivity) ha |>.mpr (by linarith)) (hu n s t hs)

end Sublevel.Data

namespace Disclosure.Dated

open Sublevel Phase.Frequencies

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure X} {μ : Measure Y} {S : Set X} {T : Set Y} {K : X → ℝ} {L : Y → ℝ}
  {r x y l m a b : ℝ} {τ : ℕ → ℕ}

/-- The first date in the next geometric block. -/
def endpoint (r : ℝ) (k : ℕ) := cut r (k+1)

theorem endpoint_bound (hr : 0 < r) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (hb : 0 < b) (hj : (j : ℝ) ^ r ≤ b * (i : ℝ) ^ r) :
    i ≤ endpoint r (Design.stage hr j) ∧
      (endpoint r (Design.stage hr j) : ℝ) ≤ (exp r⁻¹ * b ^ r⁻¹ + 1) * i := by
  obtain ⟨k, hk⟩ := Design.locate hr (hi.trans_le hij)
  rw [Design.stage_eq hr hk]
  refine ⟨hij.trans (Finset.mem_Ico.mp hk).2.le, ?_⟩
  have hc := rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg j) _) hj (inv_pos.mpr hr).le
  rw [mul_rpow hb.le (by positivity), rpow_rpow_inv (by positivity) hr.ne',
    rpow_rpow_inv (by positivity) hr.ne'] at hc
  have hu := (Nat.ceil_le.mp (Finset.mem_Ico.mp hk).1).trans hc
  refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add, mul_comm, add_mul,
    mul_assoc, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (exp_pos _).le)
    (by exact_mod_cast hi : 1 ≤ (i : ℝ))

/-- A comparison that allows arbitrary constant factors and any
positive cost in exponential moments. The lower and upper population
numerators need not use the same temperature. -/
def Envelope (ν : Measure X) (S : Set X) (K : X → ℝ) (μ : Measure Y)
    (T : Set Y) (L : Y → ℝ) (r : ℝ) (D F : Pay) :=
  ∀ ε > (0 : ℝ), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ᶠ n in atTop,
      exp (-(ε * D n)) * ratio ν S K μ T L r b 1 n ≤ C * F n ∧
      F n ≤ C * (exp (ε * D n) * ratio ν S K μ T L r a 1 n)

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
  {q : Measure A} {Xs : ℕ → Ω → A} {ω : Ω}

omit [MeasurableSpace Ω] in
/-- One endpoint absorbs the noise both at issue and at settlement.
The factor depends on the calendar's stretch but not on a date. -/
theorem Schedule.error (h : Schedule τ r x y) (hr : 0 < r)
    (q : Measure A) (Xs : ℕ → Ω → A) (ω : Ω) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ε * countError q Xs n ω ≤ 1 / 4 * peakError q Xs (endpoint r (Design.stage hr (τ n))) ω := by
  obtain ⟨b, hb, he⟩ := h.stretch
  let C := exp r⁻¹ * b ^ r⁻¹ + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨1 / (16 * C), by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with n hn hp
  obtain ⟨hl, hu⟩ := endpoint_bound hr hp (h.late n) hb hn
  refine (mul_le_mul_of_nonneg_left
    (peak_dominates (Y := fun x i => centered q x ∘ Xs i) hp hl hu ω)
    (by positivity : 0 ≤ 1/(16*C))).trans_eq ?_
  change _ * (4 * C * peakError q Xs _ ω) = _
  field_simp
  ring


omit [MeasurableSpace Ω] in
/-- A pathwise test for a single contribution. In particular a
change of calendar after observing prices cannot evade the test. -/
theorem Schedule.covered_iff (h : Schedule τ r x y) (hr : 0 < r)
    (hk : Data ν S K) (hl : Volume μ T L l m)
    (hw : Data.Preserves ν S K (fun k => 1 / 4 * peakError q Xs (endpoint r k) ω))
    {F : Pay} (hf : ∀ n, 0 ≤ F n)
    (he : Envelope ν S K μ T L r (fun n => countError q Xs n ω) F) :
    Covered τ F ↔ Bounded ν S K (l + x) (m - 1 + y) := by
  let z (k : ℕ) := 1 / 4 * peakError q Xs (endpoint r k) ω
  let Z (n : ℕ) := z (Design.stage hr n)
  obtain ⟨ε, hε, hd⟩ := h.error hr q Xs ω
  obtain ⟨a, ha, b, hb, C, hc, hh⟩ := he ε hε
  constructor
  · intro hs
    have hcomp := block_comparison hk hl hr hb one_pos h.exposure (review_nonneg τ)
      (g := fun n => exp (-Z n)) (z := fun k => exp (-z k))
      (fun _ => (exp_pos _).le) (fun k n hn => by simp only [Z, Design.stage_eq hr hn])
      (fun _ => (exp_pos _).le)
    refine (hw _ _ _ (mul_pos hb (exp_pos 1))).2 (hcomp.1 ?_)
    refine Basin.compare_series (fun n => mul_nonneg (review_nonneg τ n)
      (mul_nonneg (exp_pos _).le (ratio_nonneg ..))) ((hs.on_reviews hf).mul_left C) ?_
    filter_upwards [hh, hd] with n hn hn'
    rw [mul_left_comm C]
    by_cases ht : τ n = n
    · rw [ht] at hn'
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hn.1) (review_nonneg ..)
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hn')) (ratio_nonneg ..)
    simp [review, ht]
  intro hs
  obtain ⟨c, hc', ht⟩ := h.stretch
  have hcomp := block_comparison hk hl hr (div_pos ha hc') one_pos h.exposure (review_nonneg τ)
    (g := fun n => exp (Z n)) (z := fun k => exp (z k))
    (fun _ => (exp_pos _).le) (fun k n hn => by simp only [Z, Design.stage_eq hr hn])
    (fun _ => (exp_pos _).le)
  let G (n) := exp (Z n) * ratio ν S K μ T L r (a/c) 1 n
  have hg (n) : 0 ≤ G n := mul_nonneg (exp_pos _).le (ratio_nonneg ..)
  have hp : Summable (fun n => review τ n * G n) :=
    hcomp.2 ((hw _ _ _ (div_pos ha hc')).1 hs)
  refine h.cover (f := fun n => C * G n) (fun n => mul_nonneg hc (hg n))
    (by simpa only [mul_left_comm C] using hp.mul_left C) ?_
  filter_upwards [hh, hd, ht] with n hn hn' ht'
  refine hn.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (exp_le_exp.mpr hn') ?_ (ratio_nonneg ..) (exp_pos _).le) hc)
  have hu : a / c * (τ n : ℝ) ^ r ≤ a * (n : ℝ) ^ r := by
    refine (mul_le_mul_of_nonneg_left ht' (div_pos ha hc').le).trans_eq ?_
    field_simp
  have hm := rpow_le_rpow (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_le.mpr (h.late n)) hr.le
  exact div_le_div₀ (laplace_ge ..) (decreasing hk.region hk.finite hk.measurable
    hk.nonneg (by positivity) hu) (hl.positive (by positivity)) (decreasing hl.region
      hl.finite hl.measurable hl.nonneg (by positivity) (mul_le_mul_of_nonneg_left hm one_pos.le))


/-- A bounded-below normalizer can itself incur the random cost.
Split the available exponent between numerator and denominator. -/
theorem Envelope.div {D F G : Pay} (h : Envelope ν S K μ T L r D F)
    (hd : ∀ n, 0 ≤ D n) (hf : ∀ n, 0 ≤ F n)
    (hg : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ G n)
    (hu : ∀ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, G n ≤ M * exp (δ * D n)) :
    Envelope ν S K μ T L r D (fun n => F n / G n) := by
  intro ε hε
  obtain ⟨c, hc, hl⟩ := hg
  obtain ⟨M, hM, hm⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨a, ha, b, hb, C, hC, he⟩ := h (ε / 2) (half_pos hε)
  refine ⟨a, ha, b, hb, max (M * C) (C/c), by positivity, ?_⟩
  filter_upwards [hl, hm, he] with n hn hm' ht
  have hp := hc.trans_le hn
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..)
      (div_nonneg (hf _) hp.le))
    rw [← mul_div_assoc, le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left hm' (mul_nonneg (exp_pos _).le (ratio_nonneg ..))).trans ?_
    rw [mul_assoc M]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.1 hM)
    rw [show exp (-(ε / 2 * D n)) = exp (-(ε * D n)) * exp (ε / 2 * D n) by
      rw [← exp_add]
      congr 1
      ring]
    exact le_of_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..)
    (mul_nonneg (exp_pos _).le (ratio_nonneg ..)))
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg hC (mul_nonneg (exp_pos _).le (ratio_nonneg ..)))
    (ht.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (half_le_self hε.le) (hd n))) (ratio_nonneg ..)) hC)) hc hn

end Disclosure.Dated

namespace Phase.Basin

open Frequencies Disclosure.Dated

variable {X I : Type*} [MeasurableSpace X] [Fintype X] [Nonempty X] {q : Measure X}
  {Xs : ℕ → Ω → X} {ω : Ω} {u : Pay} {ε : ℝ} (B C : Basin q)

theorem calendar_square (hu : PowerCalendar u (1 / 2)) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, n * u n ^ 2 ≤ M := by
  obtain ⟨_, _, b, hb, he⟩ := hu.scale
  refine ⟨b^2, ?_⟩
  filter_upwards [he, hu.positive, eventually_gt_atTop 0] with n hn hp hi
  have ht := pow_le_pow_left₀ (by positivity) hn.2 2
  rw [← sqrt_eq_rpow, mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ))
  linarith

variable [MeasurableSingletonClass X] [IsProbabilityMeasure q]

omit [MeasurableSpace Ω] in
/-- The price of the contrast term is an *arbitrarily small* multiple
of the count error, at the cost of a larger constant. -/
theorem critical_fit (hw : Tame q Xs ω) (hu : PowerCalendar u (1 / 2))
    (hd : ∀ n, 0 ≤ countError q Xs n ω) (he : B.loss = C.loss) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |n * u n * (B.fit Xs (n, ω) - C.fit Xs (n, ω))| ≤
      M + ε * countError q Xs n ω := by
  obtain ⟨M, hm⟩ := calendar_square hu
  let E := ∫ x, (C.contrast B x)^2 ∂q
  have hn : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  let δ := ε / (weight q + 1)
  have hq := weight_nonneg q
  have hp : 0 < δ := by unfold δ; positivity
  have hδ : δ * weight q / 8 ≤ ε := by
    rw [show δ = ε / (weight q + 1) from rfl, div_mul_eq_mul_div, div_le_iff₀
      (by norm_num : (0:ℝ) < 8), div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨M / (2 * δ) * E, ?_⟩
  filter_upwards [hm, hu.positive, eventually_gt_atTop 0] with n hm' hu' hn'
  have hb := hw.bound n hn' (C.contrast B) (δ / u n) (by positivity)
  rw [contrast_mean _ _ Integrable.of_finite Integrable.of_finite, he, sub_self,
    mul_zero, sub_zero, contrast_sum, ← mul_sub] at hb
  rw [mul_comm (n : ℝ), mul_assoc, abs_mul, abs_of_pos hu']
  refine (mul_le_mul_of_nonneg_left hb hu'.le).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc (u n) _ (countError ..),
    show u n * (n / (2 * (δ / u n))) = n * u n ^ 2 / (2 * δ) by field_simp,
    show u n * (δ / u n * weight q / 8) = δ * weight q / 8 by field_simp]
  exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm'
    (by positivity)) hn) (mul_le_mul_of_nonneg_right hδ (hd n))


omit [MeasurableSpace Ω] in
theorem critical_window (hw : Tame q Xs ω) (hu : PowerCalendar u (1 / 2))
    (hd : ∀ n, 0 ≤ countError q Xs n ω) (hl : C.loss ≤ B.loss) (hε : 0 < ε) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      LikelihoodBounds B.W (B.relativeLoss C) (B.relativeKernel C Xs ω u n)
        a b (M + ε * countError q Xs n ω) ((n : ℝ) ^ ((1:ℝ) / 2)) := by
  rcases hl.eq_or_lt with he|he
  · obtain ⟨a, ha, b, hb, z, hz⟩ := B.annealed_window hw hu
    obtain ⟨M, hh⟩ := B.critical_fit C hw hu hd he.symm hε
    refine ⟨a, ha, b, hb, z + M, ?_⟩
    filter_upwards [hz, hh] with n hn h w hw'
    obtain ⟨lo, hi⟩ := hn w hw'
    rw [relativeLoss, he, sub_self, add_zero, relativeKernel]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_pos _).le)
      rw [← exp_add, exp_le_exp]
      linarith [(abs_le.mp h).2]
    refine le_trans (mul_le_mul_of_nonneg_left hi (exp_pos _).le) ?_
    rw [← exp_add, exp_le_exp]
    linarith [(abs_le.mp h).1]
  obtain ⟨a, ha, b, hb, z, hz⟩ :=
    B.relative_window C hw hu he.le (fun h => (he.ne' h).elim)
  refine ⟨a, ha, b, hb, z, ?_⟩
  filter_upwards [hz] with n hn w hw'
  have h := mul_nonneg hε.le (hd n)
  exact ⟨le_trans (exp_le_exp.mpr (by linarith)) (hn w hw').1,
    le_trans (hn w hw').2 (exp_le_exp.mpr (by linarith))⟩

omit [MeasurableSpace Ω] in
theorem critical_part (hw : Tame q Xs ω) (hu : PowerCalendar u (1 / 2))
    (hd : ∀ n, 0 ≤ countError q Xs n ω) (hl : C.loss ≤ B.loss)
    {ν : Measure (Fin B.d → ℝ)} (hf : ν B.W ≠ ⊤) :
    Envelope ν B.W (B.relativeLoss C) C.base C.W C.excess (1 / 2)
      (fun n => countError q Xs n ω) (B.part C ν Xs ω u (1 / 2)) := by
  intro ε hε
  obtain ⟨a, ha, b, hb, M, he⟩ := B.critical_window C hw hu hd hl hε
  refine ⟨a, ha, b, hb, exp M, (exp_pos _).le, ?_⟩
  filter_upwards [he] with n hn
  have h := (B.relative_data C hl hf).integral_bounds (B.relative_measurable ..)
    ha.le hb.le (by positivity) hn
  simp only [Sublevel.ratio, one_mul, part, ← mul_div_assoc]
  constructor
  · refine div_le_div_of_nonneg_right ?_ (laplace_ge ..)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.1 (exp_pos _).le)
    rw [← mul_assoc, ← exp_add, neg_add, add_neg_cancel_left]
  rw [← mul_assoc, ← exp_add]
  exact div_le_div_of_nonneg_right h.2 (laplace_ge ..)


omit [MeasurableSpace Ω] in
theorem critical_bounded (hw : Tame q Xs ω) (hu : PowerCalendar u (1 / 2))
    (hd : ∀ n, 0 ≤ countError q Xs n ω) (ht : B.Trailing C) (hε : 0 < ε) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, B.part C B.base Xs ω u (1 / 2) n ≤
      M * exp (ε * countError q Xs n ω) := by
  rcases ht with hl|⟨hl, hm⟩
  · obtain ⟨M, hp, he⟩ := B.bounded_part C hw hu (.inl hl) (fun h => (hl.ne' h).elim)
    exact ⟨M, hp.le, he.mono fun n hn => hn.trans (le_mul_of_one_le_right hp.le
      (one_le_exp_iff.mpr (mul_nonneg hε.le (hd _))))⟩
  obtain ⟨a, ha, _, _, b, hb, he⟩ := B.critical_part C hw hu hd hl.le B.law.finite _ hε
  obtain ⟨M, hp, hu'⟩ := B.partition_order C hm ha
  have ht := (tendsto_rpow_atTop hu.pos).comp tendsto_natCast_atTop_atTop
  have hf : B.relativeLoss C = B.excess := by funext w; simp [relativeLoss, hl]
  refine ⟨b * M, by positivity, ?_⟩
  filter_upwards [he, ht.eventually hu'] with n hn ht'
  refine hn.2.trans ?_
  rw [mul_assoc b M, mul_comm M]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) hb
  rw [Sublevel.ratio, hf, one_mul, div_le_iff₀ (C.law.positive (by positivity))]
  exact ht'

variable [Fintype I] (H : I → Basin q) (j : I) (g : ∀ i, (Fin (H i).d → ℝ) → ℝ)
  {v : I → ℝ} {x y : ℝ} {τ : ℕ → ℕ}

omit [MeasurableSpace Ω] in
theorem critical_mix (hw : Tame q Xs ω) (hu : PowerCalendar u (1 / 2))
    (hd : ∀ n, 0 ≤ countError q Xs n ω) (hj : Optimal (profiles H 1) j)
    (hv : ∀ i, 0 < v i) :
    let G := mix H j (fun i => (H i).base) v Xs ω u (1 / 2)
    (∀ n, 0 ≤ G n) ∧ (∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ G n) ∧
    ∀ ε > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, G n ≤ M * exp (ε * countError q Xs n ω) := by
  refine ⟨fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (part_nonneg ..), ?_, ?_⟩
  · obtain ⟨c, hp, he⟩ := (H j).positive_part hw hu
    refine ⟨v j * c, mul_pos (hv j) hp, ?_⟩
    filter_upwards [he] with n hn
    refine (mul_le_mul_of_nonneg_left hn (hv j).le).trans ?_
    exact Finset.single_le_sum
      (f := fun i => v i * (H i).part (H j) (H i).base Xs ω u (1 / 2) n)
      (fun i _ => mul_nonneg (hv i).le (part_nonneg ..)) (Finset.mem_univ j)
  intro ε hε
  choose M hp he using fun i =>
    (H i).critical_bounded (H j) hw hu hd (trailing_of_optimal H j hj i) hε
  refine ⟨∑ i, v i * M i, Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (hp i), ?_⟩
  filter_upwards [eventually_all.mpr he] with n hn
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn i) (hv i).le

omit [MeasurableSpace Ω] in
theorem critical_cover (hw : Tame q Xs ω) (hu : PowerCalendar u (1 / 2))
    (hd : ∀ n, 0 ≤ countError q Xs n ω) (hj : Optimal (profiles H 1) j)
    (hg : ∀ i, Cost (H i).base (H i).W (g i)) (hv : ∀ i, 0 < v i)
    (ht : Schedule τ (1 / 2) x y)
    (hp : ∀ i, Sublevel.Data.Preserves (weightedPrior (H i).base (g i)) (H i).W
      ((H i).relativeLoss (H j)) (fun k => 1 / 4 * peakError q Xs (endpoint (1 / 2) k) ω)) :
    Covered τ (pooledDiscounts H g v Xs ω u) ↔
      ∀ i, (H i).loss = (H j).loss → Sublevel.Bounded
        (weightedPrior (H i).base (g i)) (H i).W (H i).excess
        ((H j).lam + x) ((H j).m - 1 + y) := by
  let G := mix H j (fun i => (H i).base) v Xs ω u (1 / 2)
  let ν i := weightedPrior (H i).base (g i)
  let F i := (H i).part (H j) (ν i) Xs ω u (1 / 2)
  obtain ⟨hn, hl, hb⟩ := critical_mix H j hw hu hd hj hv
  have hf (i) (n) : 0 ≤ F i n / G n := div_nonneg (part_nonneg ..) (hn n)
  refine ((covered_test τ I).positive_mix hv (pooledDiscounts_nonneg H g hg hv Xs ω u)
    (f := fun i n => F i n / G n) hf ?_).trans (forall_congr' fun i => ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mix_eq H j g hw hg v u _ hn, mix, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => mul_div_assoc ..
  have ho := (trailing_of_optimal H j hj i).loss_le
  have hi := (H i).critical_part (H j) hw hu hd ho (hg i).finite
  refine (ht.covered_iff hu.pos ((H i).relative_data (H j) ho (hg i).finite)
    (H j).law (hp i) (hf i) (hi.div hd (fun _ => part_nonneg ..) hl hb)).trans ?_
  exact (H i).relative_budget (H j) ho (ν i) _ _


open LogicalInduction.Imprecise

variable [IsProbabilityMeasure P]

omit [Fintype X] in
/-- **Exact portfolio criterion including the square-root boundary.**
Fix the family and the nonnegative observable. Almost surely, every
choice of review calendar, orders, prior weights and temperatures
obeys this equivalence. Incompatible optimal laws are allowed
through the entire range 0 < r ≤ 1 / 2. -/
theorem review_ae [Finite X] (hiid : IsIIDSample q Xs P)
    (hj : Optimal (profiles H 1) j) (hg : ∀ i, Cost (H i).base (H i).W (g i)) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ (u : Pay) (r : ℝ), PowerCalendar u r →
      (r ≤ 1 / 2 ∨ ∀ i, (H i).loss = (H j).loss → (H i).reference =ᵐ[q] (H j).reference) →
      ∀ (τ : ℕ → ℕ) (x y : ℝ), Schedule τ r x y → ∀ R : Pay,
      IsBidAskLogicalInductor (live τ) payoff Set.univ
        (book τ (pooledDiscounts H g v Xs ω u) R) ↔
        (∀ i, (H i).loss = (H j).loss → Sublevel.Bounded
          (weightedPrior (H i).base (g i)) (H i).W (H i).excess
          ((H j).lam + x) ((H j).m - 1 + y)) ∧ PositiveReserve R := by
  let := Fintype.ofFinite X
  have hp := ae_all_iff.mpr fun i =>
    ((H i).relative_data (H j) (trailing_of_optimal H j hj i).loss_le (hg i).finite).preserves_ae
      (peak_bound hiid) (endpoint (1 / 2))
  filter_upwards [tame hiid, hp] with ω hw he v hv u r hu hr τ x y ht R
  by_cases h : r = 1 / 2
  · subst r
    rw [book_iff ht.late, critical_cover H j g hw hu
      (fun n => (Frequencies.noise hiid).nonneg n ω) hj hg hv ht he]
  exact ht.pooled_iff H j g hw hu hj
    (fun i hi => hr.imp (fun hr => hr.lt_of_ne h) (fun he => he i hi)) hg hv

omit [Fintype X] in
/-- Classify all empirical posterior shares simultaneously, even
under data-dependent choice of the calendar or component. -/
theorem share_review_ae [Finite X] (hiid : IsIIDSample q Xs P) (hj : Optimal (profiles H 1) j) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ (u : Pay) (r : ℝ), PowerCalendar u r →
      (r ≤ 1 / 2 ∨ ∀ i, (H i).loss = (H j).loss → (H i).reference =ᵐ[q] (H j).reference) →
      ∀ (τ : ℕ → ℕ) (x y : ℝ), Schedule τ r x y → ∀ R : Pay, PositiveReserve R → ∀ i,
      IsBidAskLogicalInductor (live τ) payoff Set.univ
        (book τ (share H i v Xs ω u) R) ↔
        ((H i).loss = (H j).loss → (H j).lam + x < (H i).lam ∨
          (H j).lam + x = (H i).lam ∧ ((H i).m : ℝ) < (H j).m - 1 + y) := by
  classical
  let f := fun (i k : I) => if k = i then (1 : C(Fin (H k).d → ℝ, ℝ)) else 0
  have ht := ae_all_iff.mpr fun i => review_ae H j (fun k => Sublevel.Region.square (f i k))
    hiid hj fun k => (H k).sublevelRegion.cost (f i k)
  filter_upwards [ht] with ω hw v hv u r hu hr τ x y hτ R hR i
  rw [share_indicator]
  refine (hw i v hv u r hu hr τ x y hτ R).trans ((and_iff_left hR).trans ?_)
  rw [← (H i).sublevelRegion.top_threshold (H i).exponents, Ideal.eq_top_iff_one]
  constructor
  · intro he hl
    rw [(H i).sublevelRegion.mem_iff]
    simpa only [f, ite_true] using he i hl
  intro he k hl
  rw [← (H k).sublevelRegion.mem_iff]
  by_cases hk : k = i
  · subst k
    simpa only [f, ite_true] using he hl
  simp only [f, hk, ite_false, Ideal.zero_mem]


omit [Fintype X] in
/-- One event classifies all reported unions. Neither a coarsening
nor a threshold choice after observing the data changes this law. -/
theorem report_review_ae [Finite X] (hiid : IsIIDSample q Xs P)
    (hj : Optimal (profiles H 1) j) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ (u : Pay) (r : ℝ), PowerCalendar u r →
      (r ≤ 1 / 2 ∨ ∀ i, (H i).loss = (H j).loss → (H i).reference =ᵐ[q] (H j).reference) →
      ∀ (τ : ℕ → ℕ) (x y : ℝ), Schedule τ r x y → ∀ R : Pay, PositiveReserve R → ∀ S : Finset I,
      IsBidAskLogicalInductor (live τ) payoff Set.univ
        (book τ (fun n => ∑ i ∈ S, share H i v Xs ω u n) R) ↔
        ∀ i ∈ S, (H i).loss = (H j).loss → (H j).lam + x < (H i).lam ∨
          (H j).lam + x = (H i).lam ∧ ((H i).m : ℝ) < (H j).m - 1 + y := by
  filter_upwards [share_review_ae H j hiid hj] with ω hw v hv u r hu hr τ x y ht R hR S
  simp_rw [book_report H S ht.late hv hR, hw v hv u r hu hr τ x y ht R hR]

omit [Fintype X] in
/-- With daily settlement, the same result classifies unbounded
settled profit, efficient one-share buying and bounded-short exploitation. -/
theorem daily_ae [Finite X] (hiid : IsIIDSample q Xs P)
    (hj : Optimal (profiles H 1) j) (hg : ∀ i, Cost (H i).base (H i).W (g i)) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ (u : Pay) (r : ℝ), PowerCalendar u r →
      (r ≤ 1 / 2 ∨ ∀ i, (H i).loss = (H j).loss → (H i).reference =ᵐ[q] (H j).reference) →
      Boundary (pooledDiscounts H g v Xs ω u) (¬ localBudgets H j g r) := by
  have hp : PositiveReserve (fun _ => 1) := ⟨1, one_pos, Eventually.of_forall fun _ => le_rfl⟩
  filter_upwards [review_ae H j g hiid hj hg] with ω hw v hv u r hu hr
  have hd := pooledDiscounts_nonneg H g hg hv Xs ω u
  have he := hw v hv u r hu hr id r⁻¹ 0 (Schedule.daily hu.pos) (fun _ => 1)
  simp only [book_iff (τ := id) (fun _ => le_rfl), covered_daily hd, and_iff_left hp, add_zero]
    at he
  exact (Disclosure.boundary_iff hd).mpr (not_congr he)

end Phase.Basin
end Rati.SLT
