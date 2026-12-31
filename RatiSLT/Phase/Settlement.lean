/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InductionThreshold
import RatiSLT.Phase.Risk

/-!
# From stochastic free energies to settled gains

A succession of *marginal* lower bounds in probability already implies
a pathwise divergence theorem. On any set of paths with bounded total
variation, sufficiently many of the discounts must fall below their
bounds, weighted by the proposed rates. Cover each exception by a
measurable set of the same measure and use Markov's inequality once on
a whole finite block. No independence, measurability of the statistics,
or uniform-in-time probability estimate is required.

The reverse implication needs more information about the upper tails.
We give an integrable upper test, a pathwise version, and an exact phase
criterion for posterior discounts. The market uses one order per date
and the next disclosure is true. The statistical observations determine
the prices and are distinct from the disclosures.
-/

noncomputable section

namespace Rati.SLT

open Filter MeasureTheory Real Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {r : ℕ → ℝ}

/-- Finite-block form. If the lower bounds fail with probability at most
`δ` individually, the common budget `B` on a set of paths `S` controls
the sum of the proposed lower bounds as soon as `P.real S > δ`. -/
theorem block_budget {S : Set Ω} {δ B : ℝ} (u : Finset ℕ)
    (hr : ∀ n ∈ u, 0 ≤ r n)
    (hp : ∀ n ∈ u, P.real {ω | Y n ω < r n} ≤ δ)
    (hB : ∀ ω ∈ S, ∑ n ∈ u, ‖Y n ω‖ ≤ B) :
    (P.real S - δ) * ∑ n ∈ u, r n ≤ B * P.real S := by
  let U (n : ℕ) := toMeasurable P {ω | Y n ω < r n}
  let X (n : ℕ) := (U n).indicator (fun _ => r n)
  have hm (n : ℕ) : MeasurableSet (U n) := measurableSet_toMeasurable _ _
  have hi (n : ℕ) (_ : n ∈ u) : Integrable (X n) P :=
    (integrable_const _).indicator (hm n)
  have hn (n : ℕ) (h : n ∈ u) (ω : Ω) : 0 ≤ X n ω :=
    indicator_nonneg (fun _ _ => hr n h) _
  let R := ∑ n ∈ u, r n
  have hei : ∫ ω, ∑ n ∈ u, X n ω ∂P ≤ δ * R := by
    rw [integral_finsetSum u hi, show δ * R = _ from Finset.mul_sum _ _ _]
    refine Finset.sum_le_sum fun n h => ?_
    dsimp only [X]
    rw [integral_indicator_const _ (hm n), smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hr n h)
    simpa only [measureReal_def, U, measure_toMeasurable] using hp n h
  have hδ : 0 ≤ δ * R := le_trans
    (integral_nonneg fun ω => Finset.sum_nonneg fun n h => hn n h ω) hei
  have hc : (R - B) * P.real S ≤ δ * R := by
    rcases le_total (R - B) 0 with hb | hb
    · exact (mul_nonpos_of_nonpos_of_nonneg hb measureReal_nonneg).trans hδ
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hb)
      ((mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω => Finset.sum_nonneg fun n h => hn n h ω)
        (integrable_finsetSum _ hi) _).trans hei)
    intro ω hω
    change R - B ≤ ∑ i ∈ u, X i ω
    apply sub_le_iff_le_add.mpr
    refine le_trans ?_ (add_le_add le_rfl (hB ω hω))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n h => ?_
    by_cases hw : ω ∈ U n
    · simp only [X, indicator_of_mem hw, le_add_iff_nonneg_right, norm_nonneg]
    · have hle : r n ≤ Y n ω := le_of_not_gt fun e =>
        hw (subset_toMeasurable P {ω | Y n ω < r n} e)
      exact (hle.trans (le_abs_self _)).trans (le_add_of_nonneg_left (hn n h ω))
  change (P.real S - δ) * R ≤ _
  linarith

/-- A lower probability bound transfers to the whole infinite series.
The exceptional probability is preserved exactly, even for arbitrary
dependence between successive statistics. -/
theorem summable_prob_le {δ : ℝ} (hδ : 0 ≤ δ)
    (hr : ∀ᶠ n in atTop, 0 ≤ r n) (hs : ¬ Summable r)
    (hp : ∀ᶠ n in atTop, P.real {ω | Y n ω < r n} ≤ δ) :
    P.real {ω | Summable (fun n => Y n ω)} ≤ δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.and hp)
  let S (k : ℕ) := {ω | ∀ u : Finset ℕ, ∑ n ∈ u, ‖Y (n + N) ω‖ ≤ k}
  have hm : Monotone S :=
    fun _ _ h _ hw u => (hw u).trans (by exact_mod_cast h)
  have hsub : {ω | Summable (fun n => Y n ω)} ⊆ ⋃ k, S k := by
    intro ω hω
    have hn := ((summable_nat_add_iff N).mpr hω).norm
    obtain ⟨k, hk⟩ := exists_nat_gt (∑' n, ‖Y (n + N) ω‖)
    exact mem_iUnion.mpr ⟨k, fun u => (hn.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans hk.le⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hδ, ofReal_measureReal]
  refine (measure_mono hsub).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun k => ?_
  rw [← ofReal_measureReal, ENNReal.ofReal_le_ofReal_iff hδ]
  by_contra! h
  refine hs ((summable_nat_add_iff N).mp (summable_of_sum_le (c := k * P.real (S k) /
    (P.real (S k) - δ)) (fun n => (hN (n + N) (Nat.le_add_left _ _)).1) ?_))
  intro u
  rw [le_div_iff₀ (sub_pos.mpr h), mul_comm]
  exact block_budget (Y := fun n => Y (n + N)) u
    (fun n _ => (hN (n + N) (Nat.le_add_left _ _)).1)
    (fun n _ => (hN (n + N) (Nat.le_add_left _ _)).2) (fun _ hw => hw u)

/-- Divergence from the lower half of a stochastic order. In particular
the clock need not draw fresh samples on each date. -/
theorem HasRateInProbability.ae_diverges (h : HasRateInProbability P Y r)
    (hr : ∀ᶠ n in atTop, 0 ≤ r n) (hs : ¬ Summable r) :
    ∀ᵐ ω ∂P, ¬ Summable (fun n => Y n ω) := by
  rw [ae_iff]
  simp only [not_not]
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  rw [zero_add]
  obtain ⟨a, ha, b, _, he⟩ := h _ hε
  refine summable_prob_le hε.le (hr.mono fun n hn => mul_nonneg ha.le hn)
    (mt (summable_mul_left_iff ha.ne').mp hs) ?_
  filter_upwards [he] with n hn
  rw [← ENNReal.ofReal_le_ofReal_iff hε.le, ofReal_measureReal]
  refine (measure_mono ?_).trans hn
  intro ω hw hc
  exact (not_le.mpr hw) hc.1

omit [IsProbabilityMeasure P] in
/-- Tonelli's upper test. A bound on *expected* absolute size suffices.
An upper order in probability by itself leaves rare large excursions
uncontrolled. -/
theorem ae_summable_of_mean (hi : ∀ n, Integrable (Y n) P) (hs : Summable r)
    (he : ∀ᶠ n in atTop, ∫ ω, ‖Y n ω‖ ∂P ≤ r n) :
    ∀ᵐ ω ∂P, Summable (fun n => Y n ω) := by
  let X n ω := ENNReal.ofReal ‖Y n ω‖
  have hm (n) : AEMeasurable (X n) P := (hi n).aemeasurable.norm.ennreal_ofReal
  have hn (n) : 0 ≤ ∫ ω, ‖Y n ω‖ ∂P := integral_nonneg fun _ => norm_nonneg _
  have ht : Summable (fun n => ∫ ω, ‖Y n ω‖ ∂P) := by
    apply hs.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [he] with n h
    rwa [Real.norm_eq_abs, abs_of_nonneg (hn _)]
  have hlt : ∫⁻ ω, ∑' n, X n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have h (n : ℕ) : ∫⁻ ω, X n ω ∂P = ENNReal.ofReal (∫ ω, ‖Y n ω‖ ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n).norm
        (Eventually.of_forall fun _ => norm_nonneg _)).symm
    simp_rw [h]
    rw [← ENNReal.ofReal_tsum_of_nonneg hn ht]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hlt] with ω hw
  apply Summable.of_norm
  simpa only [X, ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hw.ne

namespace Disclosure

/-- The same price-blind efficient order witnesses the positive side on
all successful paths. The obstruction on the other side covers even
arbitrary real orders chosen after seeing the whole path. For the live
mark criterion a short limit is necessary. -/
structure Boundary (d : Pay) (Q : Prop) : Prop where
  buy : Settled d (fun _ => 1) ↔ Q
  funded : (∃ q, Settled d q) ↔ Q
  efficient : (∃ q, Efficient q ∧ Settled d q) ↔ Q
  live : (∃ q, (∃ A : ℝ, ∀ n, -A ≤ q n) ∧ Exploit d q) ↔ Q

theorem boundary_iff {d : Pay} (hd : ∀ n, 0 ≤ d n) {Q : Prop} :
    Boundary d Q ↔ (¬ Summable d ↔ Q) := by
  refine ⟨fun h => (settled_iff hd).symm.trans h.funded, fun h => ?_⟩
  exact ⟨⟨fun he => h.mp ((settled_iff hd).mp ⟨_, he⟩), fun e => buy_settled hd (h.mpr e)⟩,
    (settled_iff hd).trans h, (efficient_settled_iff hd).trans h, (limited_iff hd).trans h⟩

/-- The full boundary under a first-moment upper bound. -/
theorem boundary_of_mean (h : HasRateInProbability P Y r)
    (hd : ∀ n ω, 0 ≤ Y n ω) (hr : ∀ᶠ n in atTop, 0 ≤ r n)
    (hi : ∀ n, Integrable (Y n) P) {C : ℝ}
    (he : ∀ᶠ n in atTop, ∫ ω, Y n ω ∂P ≤ C * r n) :
    ∀ᵐ ω ∂P, Boundary (fun n => Y n ω) (¬ Summable r) := by
  by_cases hs : Summable r
  · have h' := ae_summable_of_mean hi (hs.mul_left C)
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hd _ _)] using he)
    filter_upwards [h'] with ω hw
    exact (boundary_iff (fun n => hd n ω)).mpr (by simp [hs, hw])
  · filter_upwards [h.ae_diverges hr hs] with ω hw
    exact (boundary_iff (fun n => hd n ω)).mpr (by simp [hs, hw])

end Disclosure

namespace Phase

open Disclosure

/-- For a denominator profile `s` and a numerator profile `t`, when does
the corresponding evidence ratio permit unbounded settled profit?
The extensive term takes priority over both logarithmic terms. -/
def Profile.Pays (s t : Profile) : Prop :=
  t.linear < s.linear ∨ s.linear = t.linear ∧
    Disclosure.Pays 1 s.logCoeff s.logLogCoeff t.logCoeff t.logLogCoeff

/-- Sharp series test for a ratio of arbitrary free-energy profiles. -/
theorem Profile.pays_iff (s t : Profile) :
    s.Pays t ↔ ¬ Summable (fun n => exp (s.score n - t.score n)) := by
  rcases lt_trichotomy s.linear t.linear with h | h | h
  · have hne : ¬ s.Pays t := by simp [Pays, h.not_gt, h.ne]
    suffices Summable (fun n => exp (s.score n - t.score n)) by simp [hne, this]
    let a := (s.linear - t.linear) / 2
    have ha : a < 0 := by unfold a; linarith
    refine (summable_geometric_of_lt_one (exp_pos a).le
      (exp_lt_one_iff.mpr ha)).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop 0,
      (s.score_div.sub t.score_div).eventually (gt_mem_nhds
        (show s.linear - t.linear < a by unfold a; linarith))] with n hn hn'
    simp only [← sub_div] at hn'
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_nat_mul, exp_le_exp, mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn').le
  · have he : (fun n => exp (s.score n - t.score n)) =ᶠ[atTop]
        profile (s.logCoeff - t.logCoeff) (t.logLogCoeff - s.logLogCoeff) := by
      filter_upwards [eventually_gt_atTop 1] with n hn
      have hn' : (1:ℝ) < n := by exact_mod_cast hn
      rw [profile, rpow_def_of_pos (one_pos.trans hn'), rpow_def_of_pos (log_pos hn'),
        ← exp_add]
      unfold score
      rw [h]
      congr 1
      ring
    rw [Pays, h, lt_self_iff_false, false_or, and_iff_right rfl,
      summable_congr_atTop he, profile_iff, Disclosure.Pays, one_mul]
    constructor
    · rintro (e|⟨e,f⟩) (a|⟨a,b⟩) <;> linarith
    · intro hn
      rcases lt_trichotomy (t.logCoeff - s.logCoeff) 1 with he | he | he
      · exact .inl he
      · exact .inr ⟨he, le_of_not_gt fun hm => hn (.inr ⟨by linarith, hm⟩)⟩
      · exact (hn (.inl (by linarith))).elim
  · refine ⟨fun _ hs => ?_, fun _ => .inl h⟩
    have ht := (show t.Ahead s from .inl h).gap
    obtain ⟨n, hn, hn'⟩ := ((ht.eventually_ge_atTop 0).and
      (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
    exact hn'.not_ge (one_le_exp hn)

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {F : ℕ × Ω → I → ℝ} {G : ℕ × Ω → J → ℝ} {s : I → Profile} {t : J → Profile}
  {U : I → Prop} {V : J → Prop} {R : I → J → Prop} {A : ℕ × Ω → ℝ}

/-- Posterior *mass* of any queried basin, normalized against any
optimal competitor, including when the denominator has several leaders. -/
theorem Expansion.posterior_rate (h : Expansion P F s A) (i : I) {j : I} (hj : Optimal s j) :
    HasRateInProbability P (fun n ω => posterior (F (n, ω)) i)
      (fun n => exp ((s j).score n - (s i).score n)) := by
  have h' : Expansion P (fun x (_ : Unit) => F x i) (fun _ => s i) A := fun _ => h i
  have he := ((h.paired h').rate_iff (fun n => (s j).score n - (s i).score n)).mpr
    (fun k _ hk _ _ => ⟨0, by simp [hk.eq_of_optimal hj]⟩)
  simpa only [evidenceRatio_eq, Fintype.sum_unique, posterior_apply] using he

/-- Buying one unit on every date is almost surely funded with unbounded
settled profit, even for a basin whose mass tends to zero. -/
theorem Expansion.buy_settled (h : Expansion P F s A) {i j : I} (hj : Optimal s j)
    (hp : (s j).Pays (s i)) :
    ∀ᵐ ω ∂P, Settled (fun n => posterior (F (n, ω)) i) (fun _ => 1) := by
  filter_upwards [(h.posterior_rate i hj).ae_diverges
    (Eventually.of_forall fun n => (exp_pos _).le) ((Profile.pays_iff _ _).mp hp)] with ω hw
  exact Disclosure.buy_settled (fun n => (posterior_pos _ _).le) hw

/-- Only an upper estimate on one odds ratio is needed for the converse.
The bound may depend on the sample path. No lower estimate outside the
marginal probability bounds provided by the expansion is needed. -/
theorem Expansion.boundary (h : Expansion P F s A) {i j : I} (hj : Optimal s j)
    (hu : ¬(s j).Pays (s i) → ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n in atTop,
      exp (F (n, ω) j - F (n, ω) i) ≤ C * exp ((s j).score n - (s i).score n)) :
    ∀ᵐ ω ∂P, Boundary (fun n => posterior (F (n, ω)) i) ((s j).Pays (s i)) := by
  by_cases hp : (s j).Pays (s i)
  · filter_upwards [h.buy_settled hj hp] with ω hw
    have hd : ∀ n, 0 ≤ posterior (F (n, ω)) i := fun n => (posterior_pos _ _).le
    exact (boundary_iff hd).mpr ⟨fun _ => hp, fun _ => (settled_iff hd).mp ⟨_, hw⟩⟩
  filter_upwards [hu hp] with ω hw
  obtain ⟨C, hc⟩ := hw
  have hs := not_not.mp (mt (Profile.pays_iff _ _).mpr hp)
  refine (boundary_iff (fun n => (posterior_pos _ _).le)).mpr
    ⟨fun hn => (hn ?_).elim, fun e => (hp e).elim⟩
  apply (hs.mul_left C).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hc] with n hn
  rw [Real.norm_eq_abs, abs_of_pos (posterior_pos _ _)]
  exact (posterior_le_odds _ i j).trans hn

namespace Paired

variable (h : Paired P F G U V R s t)
include h

/-- Even one visible pair on the profitable side precludes almost-sure
summability. The bound is on the *outer* probability of summability,
so the complementary divergence event has positive inner probability. -/
theorem summable_lt_one {i : I} {j : J} (hi : U i) (hj : V j) (hr : R i j)
    (hp : (s i).Pays (t j)) :
    P.real {ω | Summable fun n => evidenceRatio (F (n, ω)) (G (n, ω))} < 1 := by
  obtain ⟨B, δ, hδ, hf⟩ := h.floor_bound hi hj hr
  have hd : 0 ≤ δ := measureReal_nonneg.trans hf.exists.choose_spec
  have hs := mt (summable_mul_left_iff (exp_ne_zero (-B))).mp ((Profile.pays_iff _ _).mp hp)
  refine lt_of_le_of_lt (summable_prob_le hd
    (Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le) hs ?_) hδ
  filter_upwards [hf] with n hn
  refine (measureReal_mono ?_).trans hn
  intro ω hw
  simp only [mem_ofPred_eq, evidenceRatio, ← exp_add, exp_lt_exp] at hw ⊢
  linarith

/-- When all visible pairs pay, the worst profile still gives a
nonsummable lower bound. The pairs need not give the same rate, and
there need not be an independent stream of observations. -/
theorem buy_settled (hp : ∀ i j, U i → V j → R i j → (s i).Pays (t j)) :
    ∀ᵐ ω ∂P, Settled (fun n => evidenceRatio (F (n, ω)) (G (n, ω))) (fun _ => 1) := by
  let K := {p : I × J // U p.1 ∧ V p.2 ∧ R p.1 p.2}
  obtain ⟨i, j, hi, hj, hr⟩ := h.exists_pair
  have : Nonempty K := ⟨⟨(i, j), hi, hj, hr⟩⟩
  let d (k : K) := (s k.val.1).difference (t k.val.2)
  obtain ⟨k, hk⟩ := exists_optimal d
  have hs := (Profile.pays_iff _ _).mp (hp _ _ k.property.1 k.property.2.1 k.property.2.2)
  have hd : ∀ᶠ n in atTop, ∀ p : K, (d k).score n ≤ (d p).score n := by
    refine eventually_all.mpr fun p => ?_
    rcases hk.eq_or_ahead p with he | he
    · simp [he]
    · exact (he.gap.eventually_ge_atTop 0).mono fun _ hn => sub_nonneg.mp hn
  suffices ∀ᵐ ω ∂P, ¬ Summable (fun n => evidenceRatio (F (n, ω)) (G (n, ω))) from
    this.mono fun _ hw => Disclosure.buy_settled (fun n => (exp_pos _).le) hw
  rw [ae_iff]
  simp only [not_not]
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  rw [zero_add]
  obtain ⟨B, hb⟩ := h.envelope hε
  refine summable_prob_le hε.le
    (Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
    (mt (summable_mul_left_iff (exp_ne_zero (-B))).mp hs) ?_
  filter_upwards [hb, hd] with n hn hn'
  refine (measureReal_mono ?_).trans hn
  rintro ω hw ⟨a, b, ha, hb', hab, he⟩
  have hl := hn' ⟨(a,b),ha,hb',hab⟩
  simp only [d, Profile.difference_score] at hl
  simp only [mem_ofPred_eq, evidenceRatio, ← exp_add, exp_lt_exp] at hw
  linarith [(abs_le.mp he).1]

end Paired

end Phase

end Rati.SLT
