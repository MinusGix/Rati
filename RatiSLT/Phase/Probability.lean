/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Competition
import RatiSLT.Empirical

/-!
# Posterior concentration and coexistence in probability

Regard a statistic as a function of `(sample size, outcome)`. This lets the
same deterministic odds calculus handle jointly dependent errors. The
filter below encodes outer probability tending to one. Its finite limits
are exactly mathlib's convergence in measure.

Tight differences on the best stratum suffice for a lower bound on each
optimal mass at arbitrarily high confidence. The remainders need not
converge jointly, and individual posterior probabilities need not converge.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Topology Real
open scoped ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The exceptional probability is measured at each horizon separately. -/
def inProbability (P : Measure Ω) [IsProbabilityMeasure P] : Filter (ℕ × Ω) where
  sets := {s | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, P.real {ω | (n, ω) ∉ s} ≤ ε}
  univ_sets := by
    intro ε hε
    exact Eventually.of_forall fun _ => by simpa using hε.le
  sets_of_superset := by
    intro s t hs hst ε hε
    filter_upwards [hs ε hε] with n hn
    refine (measureReal_mono ?_).trans hn
    exact fun _ h ht => h (hst ht)
  inter_sets := by
    intro s t hs ht ε hε
    filter_upwards [hs _ (half_pos hε), ht _ (half_pos hε)] with n h₁ h₂
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add h₁ h₂).trans_eq (add_halves ε)))
    intro ω h
    exact not_and_or.mp h

theorem eventually_inProbability {p : ℕ × Ω → Prop} :
    (∀ᶠ x in inProbability P, p x) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P.real {ω | ¬p (n, ω)} ≤ ε := Iff.rfl

theorem eventually_of_ae {p : ℕ × Ω → Prop}
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, p (n, ω)) : ∀ᶠ x in inProbability P, p x := by
  refine eventually_inProbability.mpr fun ε hε => ?_
  filter_upwards [h] with n hn
  rw [measureReal_def, ae_iff.mp hn, ENNReal.toReal_zero]
  exact hε.le

theorem horizon : Tendsto Prod.fst (inProbability P) atTop := by
  refine tendsto_atTop.mpr fun n => eventually_of_ae ?_
  exact (eventually_ge_atTop n).mono fun _ hn => ae_of_all _ fun _ => hn

instance : NeBot (inProbability P) := by
  refine ⟨fun h => ?_⟩
  have hf : ∀ᶠ _ in inProbability P, False := by rw [h]; simp
  obtain ⟨n, hn⟩ := (eventually_inProbability.mp hf (1/2) (by norm_num)).exists
  norm_num [measureReal_def] at hn

/-- Link to `TendstoInMeasure`, for any metric-valued statistic. -/
theorem tendsto_inProbability_iff {E : Type*} [PseudoMetricSpace E]
    {f : ℕ × Ω → E} {a : E} :
    Tendsto f (inProbability P) (𝓝 a) ↔
      TendstoInMeasure P (fun n ω => f (n, ω)) atTop (fun _ => a) := by
  rw [Metric.tendsto_nhds, tendstoInMeasure_iff_measureReal_dist]
  simp only [eventually_inProbability, not_lt]
  constructor
  · intro h ε hε
    refine tendsto_order.mpr ⟨fun _ hb => Eventually.of_forall fun _ =>
      hb.trans_le measureReal_nonneg, fun δ hδ => ?_⟩
    exact (h ε hε _ (half_pos hδ)).mono fun _ hn => hn.trans_lt (half_lt_self hδ)
  · intro h ε hε δ hδ
    exact ((h ε hε).eventually (gt_mem_nhds hδ)).mono fun _ hn => hn.le

/-- Stochastic boundedness, also written `Oₚ(1)`. -/
def Tight (P : Measure Ω) (R : ℕ × Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ᶠ n in atTop, P.real {ω | B < |R (n, ω)|} ≤ ε

namespace Tight

variable {R S : ℕ × Ω → ℝ}

theorem congr (h : Tight P R) (he : R =ᶠ[inProbability P] S) : Tight P S := by
  intro ε hε
  obtain ⟨B, hB⟩ := h _ (half_pos hε)
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_inProbability.mp he _ (half_pos hε)] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves ε)))
  intro ω hω
  exact or_iff_not_imp_right.mpr fun e => by simpa [not_not.mp e] using hω

theorem sub (h : Tight P R) (h' : Tight P S) : Tight P (fun x => R x - S x) := by
  intro ε hε
  obtain ⟨a, ha⟩ := h _ (half_pos hε)
  obtain ⟨b, hb⟩ := h' _ (half_pos hε)
  refine ⟨a + b, ?_⟩
  filter_upwards [ha, hb] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves ε)))
  intro ω hω
  by_contra he
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at he
  exact not_lt.mpr ((abs_sub _ _).trans (add_le_add he.1 he.2)) hω

theorem not_atTop (h : Tight P R) : ¬ Tendsto R (inProbability P) atTop := by
  intro ht
  obtain ⟨B, hB⟩ := h (1/3) (by norm_num)
  obtain ⟨n, hn, hn'⟩ := (hB.and (eventually_inProbability.mp
    (ht.eventually_gt_atTop B) (1/3) (by norm_num))).exists
  have hu : {ω | B < |R (n, ω)|} ∪ {ω | ¬B < R (n, ω)} = Set.univ := by
    ext ω
    exact iff_of_true (or_iff_not_imp_right.mpr fun e =>
      (not_not.mp e).trans_le (le_abs_self _)) (Set.mem_univ _)
  have := (measureReal_union_le _ _).trans (add_le_add hn hn')
  rw [hu] at this
  norm_num [measureReal_def] at this

/-- Adding a tight error preserves divergence, even with dependence. -/
theorem add_atTop (h : Tight P R) (hs : Tendsto S (inProbability P) atTop) :
    Tendsto (fun x => S x + R x) (inProbability P) atTop := by
  refine tendsto_atTop.mpr fun t => eventually_inProbability.mpr fun ε hε => ?_
  obtain ⟨B, hB⟩ := h _ (half_pos hε)
  filter_upwards [hB, eventually_inProbability.mp (hs.eventually_ge_atTop (t + B)) _
    (half_pos hε)] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves ε)))
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_le] at hω ⊢
  by_contra! he
  linarith [(abs_le.mp he.1).1]

/-- Tightness is sufficient to discard remainders on *any* diverging scale. -/
theorem div_tendsto_zero (h : Tight P R) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun x => R x / t x.1) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_inProbability.mpr fun ε hε => ?_
  obtain ⟨B, hB⟩ := h ε hε
  filter_upwards [hB, ht.eventually_gt_atTop 0,
    (ht.const_mul_atTop hδ).eventually_gt_atTop B] with n hn ht₀ hb
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div, abs_of_pos ht₀, not_lt,
    le_div_iff₀ ht₀] at hω ⊢
  exact hb.trans_le hω

/-- Exponentiating a tight log error gives a two-sided stochastic rate. -/
theorem exp_rate (h : Tight P R) (s : ℕ → ℝ) :
    HasRateInProbability P (fun n ω => exp (s n + R (n, ω))) (fun n => exp (s n)) := by
  intro ε hε
  obtain ⟨B, hB⟩ := h _ hε
  refine ⟨exp (-B), exp_pos _, exp B, exp_pos _, ?_⟩
  filter_upwards [hB] with n hn
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans hn)
  intro ω hω
  by_contra he
  simp only [Set.mem_ofPred_eq, not_lt, abs_le] at he
  apply hω
  simp only [← exp_add, exp_le_exp]
  constructor <;> linarith [he.1, he.2]

/-- Simultaneous high-probability bounds for a finite family of
arbitrarily dependent tight errors. -/
theorem uniform {K : Type*} [Finite K] [Nonempty K]
    {L : K → ℕ × Ω → ℝ} (h : ∀ k, Tight P (L k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, ∀ᶠ n in atTop, P.real {ω | ¬ ∀ k, |L k (n, ω)| ≤ b} ≤ ε := by
  let := Fintype.ofFinite K
  have hc : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  let δ := ε / Fintype.card K
  choose b hb using fun k => h k δ (div_pos hε hc)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  refine ⟨b k, ?_⟩
  filter_upwards [eventually_all.mpr hb] with n hn
  let bad (j) := {ω | b j < |L j (n, ω)|}
  refine (measureReal_mono (μ := P) (s₂ := ⋃ j, bad j) ?_).trans
    ((measureReal_iUnion_fintype_le bad).trans
      ((Finset.sum_le_sum (g := fun _ => δ) fun j _ => hn j).trans_eq
        (by simp [δ, mul_div_cancel₀ _ hc.ne'])))
  intro ω hω
  obtain ⟨i, hi⟩ := not_forall.mp hω
  exact Set.mem_iUnion.mpr ⟨i, (hk i (Finset.mem_univ i)).trans_lt (lt_of_not_ge hi)⟩

end Tight

/-- The two conclusions about pairwise gaps used for phase selection.
No comparison of marginal convergence-in-law limits is involved. -/
structure PhaseLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ × Ω → I → ℝ) (s : I → Profile) : Prop where
  separate : ∀ i j, (s i).Ahead (s j) →
    Tendsto (fun x => F x j - F x i) (inProbability P) atTop
  coexist : ∀ i j, s i = s j → Tight P (fun x => F x i - F x j)

variable {F : ℕ × Ω → I → ℝ} {s : I → Profile}

/-- Expansion up to an arbitrary common random term. This applies when
each empirical reference loss differs from the others by a constant. -/
def Expansion (P : Measure Ω) (F : ℕ × Ω → I → ℝ) (s : I → Profile)
    (A : ℕ × Ω → ℝ) : Prop :=
  ∀ i, Tight P (fun x => F x i - A x - (s i).score x.1)

namespace Expansion

variable {A : ℕ × Ω → ℝ}

theorem gap (h : Expansion P F s A) (i j : I) :
    Tight P (fun x => (F x j - F x i) - ((s j).score x.1 - (s i).score x.1)) := by
  refine ((h j).sub (h i)).congr (Eventually.of_forall fun x => ?_)
  ring

theorem phaseLaw (h : Expansion P F s A) : PhaseLaw P F s where
  separate i j hij := by
    refine ((h.gap i j).add_atTop (hij.gap.comp horizon)).congr fun x => ?_
    simp only [Function.comp_apply, add_sub_cancel]
  coexist i j he := by
    simpa only [he, sub_self, sub_zero] using h.gap j i

/-- Exact two-sided order of the posterior odds, also for a changing
sample-dependent common reference energy. -/
theorem odds_rate [Fintype I] [Nonempty I] (h : Expansion P F s A) (i j : I) :
    HasRateInProbability P (fun n ω => posterior (F (n, ω)) i / posterior (F (n, ω)) j)
      (fun n => exp ((s j).score n - (s i).score n)) := by
  simp_rw [odds]
  simpa only [add_sub_cancel] using (h.gap i j).exp_rate
    (fun n => (s j).score n - (s i).score n)

end Expansion

namespace PhaseLaw

/-- Exactly the strict profile comparisons have energy gaps tending
to positive infinity in probability. -/
theorem gap_iff (h : PhaseLaw P F s) (i j : I) :
    Tendsto (fun x => F x j - F x i) (inProbability P) atTop ↔ (s i).Ahead (s j) := by
  refine ⟨fun ht => ?_, h.separate i j⟩
  rcases Profile.trichotomy (s i) (s j) with h' | he | h'
  · exact h'
  · exact ((h.coexist j i he.symm).not_atTop ht).elim
  · obtain ⟨x, hx, hx'⟩ := ((ht.eventually_gt_atTop 0).and
      ((h.separate j i h').eventually_gt_atTop 0)).exists
    exact (lt_asymm (sub_pos.mp hx) (sub_pos.mp hx')).elim

variable [Fintype I] [Nonempty I]

/-- Exact criterion for unit limiting posterior mass. -/
theorem concentration_iff (h : PhaseLaw P F s) (i : I) :
    TendstoInMeasure P (fun n ω => posterior (F (n, ω)) i) atTop (fun _ => 1) ↔
      ∀ j, j ≠ i → (s i).Ahead (s j) := by
  rw [← tendsto_inProbability_iff (f := fun x => posterior (F x) i), posterior_tendsto_one_iff]
  simp_rw [h.gap_iff]

theorem vanishes (h : PhaseLaw P F s) {i : I} (hi : ¬ Optimal s i) :
    Tendsto (fun x => posterior (F x) i) (inProbability P) (𝓝 0) := by
  obtain ⟨j, hj⟩ := not_forall.mp hi
  exact posterior_tendsto_zero (h.separate j i (not_not.mp hj))

end PhaseLaw

section Support

variable [Fintype I] [Nonempty I]

/-- On the event `G`, bound a candidate's mass from below up to
arbitrarily small failure probability. A rival can either have tight
odds or be beaten on `G` with high probability. -/
theorem survives_on (i : I) (G : ℕ × Ω → Prop)
    (h : ∀ j, Tight P (fun x => F x i - F x j) ∨
      ∀ᶠ x in inProbability P, G x → F x i ≤ F x j) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, P.real {ω | G (n, ω) ∧ posterior (F (n, ω)) i < c}
      ≤ ε := by
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  let δ := ε / Fintype.card I
  have hδ : 0 < δ := div_pos hε hc
  have hup : ∀ j, ∃ B : ℝ, ∀ᶠ n in atTop,
      P.real {ω | G (n, ω) ∧ B < F (n, ω) i - F (n, ω) j} ≤ δ := by
    intro j
    rcases h j with he | ha
    · obtain ⟨B, hB⟩ := he _ hδ
      refine ⟨B, ?_⟩
      filter_upwards [hB] with n hn
      refine (measureReal_mono ?_).trans hn
      exact fun _ hω => hω.2.trans_le (le_abs_self _)
    · refine ⟨0, ?_⟩
      filter_upwards [eventually_inProbability.mp ha _ hδ] with n hn
      refine (measureReal_mono ?_).trans hn
      exact fun _ hω h' => (sub_pos.mp hω.2).not_ge (h' hω.1)
  choose B hB using hup
  have hpos : 0 < ∑ j, exp (B j) := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  refine ⟨_, inv_pos.mpr hpos, ?_⟩
  filter_upwards [eventually_all.mpr hB] with n hn
  let bad (j : I) := {ω | G (n, ω) ∧ B j < F (n, ω) i - F (n, ω) j}
  have hb : P.real (⋃ j, bad j) ≤ ε := calc
    _ ≤ ∑ j, P.real (bad j) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _j : I, δ := Finset.sum_le_sum fun j _ => hn j
    _ = ε := by simp [δ, mul_div_cancel₀ _ hc.ne']
  refine (measureReal_mono ?_).trans hb
  rintro ω ⟨hG, hω⟩
  by_contra he
  simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq, hG, true_and, not_exists, not_lt] at he
  rw [posterior_eq_inv_sum] at hω
  apply hω.not_ge
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le
    (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)
    (Finset.sum_le_sum fun j _ => exp_le_exp.mpr (he j))

/-- A support criterion sufficient for the observable of a posterior
reader. An active basin need only receive appreciable mass with probability
bounded away from zero, as happens under conflicting reference fits. -/
structure SupportLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ × Ω → I → ℝ) (active : I → Prop) : Prop where
  vanishes : ∀ {i}, ¬ active i →
    Tendsto (fun x => posterior (F x) i) (inProbability P) (𝓝 0)
  persists : ∀ {i}, active i → ∃ c > (0 : ℝ), ∃ δ < (1 : ℝ),
    ∀ᶠ n in atTop, P.real {ω | posterior (F (n, ω)) i < c} ≤ δ

theorem SupportLaw.vanishes_iff {active : I → Prop} (h : SupportLaw P F active) (i : I) :
    TendstoInMeasure P (fun n ω => posterior (F (n, ω)) i) atTop (fun _ => 0) ↔
      ¬ active i := by
  rw [← tendsto_inProbability_iff (f := fun x => posterior (F x) i)]
  refine ⟨fun ht hi => ?_, h.vanishes⟩
  obtain ⟨c, hc, δ, hδ, hlow⟩ := h.persists hi
  obtain ⟨n, hn, hn'⟩ := (hlow.and (eventually_inProbability.mp
    (ht.eventually (gt_mem_nhds hc)) _ (half_pos (sub_pos.mpr hδ)))).exists
  have hu := (measureReal_union_le _ _).trans (add_le_add hn hn')
  have hs : {ω | posterior (F (n, ω)) i < c} ∪ {ω | ¬ posterior (F (n, ω)) i < c} =
      Set.univ := Set.eq_univ_of_forall fun _ => em _
  rw [hs, probReal_univ] at hu
  linarith

/-- Even in a complete tie every optimal basin retains a positive
fraction of posterior mass with any prescribed confidence. The fraction
can depend on the confidence. -/
theorem PhaseLaw.survives (h : PhaseLaw P F s) {i : I} (hi : Optimal s i) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, P.real {ω | posterior (F (n, ω)) i < c} ≤ ε := by
  have hall (j : I) : Tight P (fun x => F x i - F x j) ∨
      ∀ᶠ x in inProbability P, True → F x i ≤ F x j := by
    rcases hi.eq_or_ahead j with he | ha
    · exact .inl (h.coexist i j he)
    · exact .inr (((h.separate i j ha).eventually_ge_atTop 0).mono
        fun _ hx _ => sub_nonneg.mp hx)
  simpa only [true_and] using survives_on i (fun _ => True) hall hε

theorem PhaseLaw.supportLaw (h : PhaseLaw P F s) : SupportLaw P F (Optimal s) where
  vanishes := h.vanishes
  persists hi := by
    obtain ⟨c, hc, ht⟩ := h.survives hi (by norm_num : (0 : ℝ) < 1/2)
    exact ⟨c, hc, 1/2, by norm_num, ht⟩

/-- The optimal stratum is exactly the set of indices that do not
vanish in probability. -/
theorem PhaseLaw.vanishes_iff (h : PhaseLaw P F s) (i : I) :
    TendstoInMeasure P (fun n ω => posterior (F (n, ω)) i) atTop (fun _ => 0) ↔
      ¬ Optimal s i :=
  h.supportLaw.vanishes_iff i

end Support

end Rati.SLT.Phase
