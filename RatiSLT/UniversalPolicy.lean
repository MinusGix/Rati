/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.UniversalCutoff

/-! # One score rule for all positive critical scales

The policy need not know the sequence of latent odds, even when
the cap oscillates. Its feasibility is equivalent to a lower bound
on the liminf of the scaled budgets.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}

variable {B S : ℕ → ℝ} {R : ℕ → Ω → ℝ}

def SufficientBudget (D : Design) (B : ℕ → ℝ) :=
  ∀ a < crossover 0, ∀ᶠ n in atTop, a ≤ root (D n) * B n

def ReversesAll (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (B : ℕ → ℝ) (R : ℕ → Ω → ℝ) :=
  (∀ n, Measurable (R n)) ∧ (∀ᶠ n in atTop, Allowed (B n) (R n)) ∧
    ∀ c > 0, ∀ S : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ S n) →
      Tendsto (fun n => time (D n) * S n) atTop (𝓝 c) →
        ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
          policyAverage P D Y n (R n) (S n) + δ ≤ policyMean P D Y n (R n) (S n)

def trimmedCap (D : Design) (B : ℕ → ℝ) (n : ℕ) :=
  min (max 0 (B n)) (crossover 0 / root (D n))

def universalRule (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (B : ℕ → ℝ) (n : ℕ) :=
  scoreRule D Y n (crossover 0) (trimmedCap D B n)

theorem trimmedCap_nonneg (D : Design) (B : ℕ → ℝ) (n : ℕ) :
    0 ≤ trimmedCap D B n :=
  le_min (le_max_left _ _) (div_nonneg (crossover_pos le_rfl).le (root_pos _).le)

theorem trimmedCap_limit (hb : SufficientBudget D B) :
    Tendsto (fun n => root (D n) * trimmedCap D B n) atTop (𝓝 (crossover 0)) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨d, hd, hu⟩ := exists_between hx
    filter_upwards [hb d hu] with n hn
    refine hd.trans_le ((div_le_iff₀' (root_pos _)).mp (le_min ?_ ?_))
    · exact ((div_le_iff₀' (root_pos _)).mpr hn).trans (le_max_right _ _)
    exact div_le_div_of_nonneg_right hu.le (root_pos _).le
  exact Eventually.of_forall fun n => lt_of_le_of_lt
    ((le_div_iff₀' (root_pos _)).mp (min_le_right _ _)) hy

theorem trimmedCap_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop) (B : ℕ → ℝ) :
    Tendsto (trimmedCap D B) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := crossover 0)).div_atTop
      (Real.tendsto_sqrt_atTop.comp (time_top (n := id) ht)))
    (trimmedCap_nonneg _ _) (fun _ => min_le_right _ _)

omit [IsProbabilityMeasure P] in
theorem universal_allowed (hx : IsProbeSample P (D n) 0 (Y n)) (B : ℕ → ℝ) :
    Allowed (trimmedCap D B n) (universalRule D Y B n) :=
  score_allowed hx _ (trimmedCap_nonneg _ _ _)

theorem universal_limits (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : SufficientBudget D B) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c)) :
    Tendsto (fun n => policyAverage P D Y n (universalRule D Y B n) (S n))
      atTop (𝓝 (gaussianEffect c)) ∧
    Tendsto (fun n => policyMean P D Y n (universalRule D Y B n) (S n))
      atTop (𝓝 (ModelEffect.fraction c (effective 0))) ∧
    gaussianEffect c < ModelEffect.fraction c (effective 0) := by
  have ha := (crossover_pos (c := 0) le_rfl).le
  have hr (n) := universal_allowed (hx n) B
  rw [← crossover_scale le_rfl]
  exact ⟨policyAverage_limit hx hd ht hs hc he (fun n => (hr n).1)
      (Eventually.of_forall fun n ω => ((hr n).2 ω).1),
    (score_optimal hx hd ht hs hc he (Eventually.of_forall (trimmedCap_nonneg _ _))
      ha (trimmedCap_limit hb)).1, (universal_iff ha).mpr le_rfl _ hc⟩


theorem universal_suffices (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : SufficientBudget D B) : ReversesAll P D Y B (universalRule D Y B) := by
  have hr (n) := universal_allowed (hx n) B
  refine ⟨fun n => (hr n).1, ?_, fun c hc S hs he => ?_⟩
  · filter_upwards [hb 0 (crossover_pos le_rfl)] with n hn
    have hp : 0 ≤ B n := nonneg_of_mul_nonneg_right hn (root_pos _)
    have huv : trimmedCap D B n ≤ B n := (min_le_left _ _).trans_eq (max_eq_right hp)
    exact ⟨(hr n).1, fun ω => ⟨((hr n).2 ω).1, ((hr n).2 ω).2.trans huv⟩⟩
  obtain ⟨hi, hj, hlt⟩ := universal_limits hx hd ht hb hs hc he
  obtain ⟨d, hd', hu⟩ := exists_between hlt
  refine ⟨d - gaussianEffect c, sub_pos.mpr hd', ?_⟩
  have hl := hi.add_const (d - gaussianEffect c)
  rw [add_sub_cancel] at hl
  exact (hl.eventually_lt hj hu).mono fun _ h => h.le

theorem universal_necessary (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : ∀ c > 0, CanReverse P D Y B (fun n => c / time (D n))) :
    SufficientBudget D B := by
  intro a ha
  have hl := (crossover_continuous 0 self_mem_Ici).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨c, hc, hca⟩ := ((show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin).and
    (hl.eventually (lt_mem_nhds ha))).exists
  have he : Tendsto (fun n => time (D n) * (c / time (D n))) atTop (𝓝 c) :=
    tendsto_const_nhds.congr fun n => (mul_div_cancel₀ _ (time_pos _).ne').symm
  obtain ⟨d, hd', hd''⟩ := (reversal_iff hx hd ht
    (Eventually.of_forall fun n => (div_pos hc (time_pos _)).le) hc he
    (crossover_pos hc.le) (crossover_eq hc.le)).mp (h c hc)
  exact hd''.mono fun n hn => (lt_trans hca hd').le.trans hn

/-- Knowing the latent sequence in advance does not reduce the least
budget that supports a reversal at every positive critical scale. -/
theorem universal_budget_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    (∃ R, ReversesAll P D Y B R) ↔ SufficientBudget D B := by
  refine ⟨?_, fun hb => ⟨_, universal_suffices hx hd ht hb⟩⟩
  rintro ⟨R, hm, ha, h⟩
  apply universal_necessary hx hd ht
  intro c hc
  have he : Tendsto (fun n => time (D n) * (c / time (D n))) atTop (𝓝 c) :=
    tendsto_const_nhds.congr fun n => (mul_div_cancel₀ _ (time_pos _).ne').symm
  obtain ⟨δ, hδ, hu⟩ := h c hc _ (Eventually.of_forall fun _ => (div_pos hc (time_pos _)).le) he
  exact ⟨R, hm, δ, hδ, ha.and hu⟩

end Rati.SLT.DiscountProbe.Local
