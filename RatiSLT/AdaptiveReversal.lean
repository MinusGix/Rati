/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreOptimum

/-! # Necessary and sufficient budget to reverse the two means

A persistent reversal requires a positive margin. There is no
assumption that the budget itself has a limit.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection
variable {B S : ℕ → ℝ} {R : ℕ → Ω → ℝ} {a b ρ : ℝ}

def CanReverse (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (B S : ℕ → ℝ) :=
  ∃ R : ℕ → Ω → ℝ, (∀ n, Measurable (R n)) ∧ ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
    Allowed (B n) (R n) ∧ policyAverage P D Y n (R n) (S n) + δ ≤ policyMean P D Y n (R n) (S n)

private theorem scale_const (D : Design) (a : ℝ) :
    Tendsto (fun n => root (D n) * (a / root (D n))) atTop (𝓝 a) :=
  tendsto_const_nhds.congr fun _ => (mul_div_cancel₀ _ (root_pos _).ne').symm

/-- The mean relative change converges to m(c) across these policies.
The adverse ordering is possible exactly above the crossover budget. -/
theorem reversal_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    (ha : 0 < a) (heq : adaptiveEffect c a = gaussianEffect c) :
    CanReverse P D Y B S ↔ ∃ d > a, ∀ᶠ n in atTop, d ≤ root (D n) * B n := by
  constructor
  · rintro ⟨R, hm, δ, hδ, hr⟩
    have hi := policyAverage_limit hx hd ht hs hc he hm (hr.mono fun _ hn ω => (hn.1.2 ω).1)
    have hl := hi.add_const δ
    have hg := (adaptiveEffect_continuous hc).continuousAt (Ici_mem_nhds ha)
    have hu : Tendsto (adaptiveEffect c) (𝓝[>] a) (𝓝 (gaussianEffect c)) :=
      heq ▸ hg.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨d, hd', hu'⟩ := ((show ∀ᶠ d in 𝓝[>] a, a < d from self_mem_nhdsWithin).and
      (hu.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)))).exists
    have hp := ha.trans hd'
    have hb (n) : 0 ≤ d / root (D n) := div_nonneg hp.le (root_pos _).le
    have hv := (finite_budget hx hd ht hs hc he (Eventually.of_forall hb) hp.le
      (scale_const D d)).2
    refine ⟨d, hd', ?_⟩
    filter_upwards [hr, hs, ht.eventually (eventually_ge_atTop 1),
      hv.eventually_lt hl hu'] with n hn hsn htn he'
    by_contra! hdn
    have hw : Allowed (d / root (D n)) (R n) :=
      ⟨hm n, fun ω => ⟨(hn.1.2 ω).1, (hn.1.2 ω).2.trans
        ((le_div_iff₀ (root_pos _)).mpr (by rw [mul_comm]; exact hdn.le))⟩⟩
    let f := fun r : {r : Ω → ℝ // Allowed (d / root (D n)) r} => policyMean P D Y n r.val (S n)
    have hh : BddAbove (range f) := ⟨upperEffect P D Y n (d / root (D n)) (S n),
      forall_mem_range.mpr fun r => policy_le (hx n) (hd n) htn (hb n) r.property hsn⟩
    exact he'.not_ge (hn.2.trans (le_ciSup hh ⟨R n, hw⟩))
  rintro ⟨d, hd', hv⟩
  have hp := ha.trans hd'
  have hb (n) : 0 ≤ d / root (D n) := div_nonneg hp.le (root_pos _).le
  let R := fun n => scoreRule D Y n d (d / root (D n))
  have hr (n) : Allowed (d / root (D n)) (R n) := score_allowed (hx n) d (hb n)
  have hj := (score_optimal hx hd ht hs hc he (Eventually.of_forall hb) hp.le
    (scale_const D d)).1
  have hi := policyAverage_limit hx hd ht hs hc he (fun n => (hr n).1)
    (Eventually.of_forall fun n ω => ((hr n).2 ω).1)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (heq.symm.trans_lt (adaptiveEffect_strict hc ha.le hp.le hd'))
  refine ⟨R, fun n => (hr n).1, δ - gaussianEffect c, sub_pos.mpr hδ, ?_⟩
  have hl := hi.add_const (δ - gaussianEffect c)
  rw [add_sub_cancel] at hl
  filter_upwards [hv, hl.eventually_lt hj hδ'] with n hn he'
  have hw : d / root (D n) ≤ B n := (div_le_iff₀ (root_pos _)).mpr (by rw [mul_comm]; exact hn)
  exact ⟨⟨(hr n).1, fun ω => ⟨((hr n).2 ω).1, ((hr n).2 ω).2.trans hw⟩⟩, he'.le⟩

end Rati.SLT.DiscountProbe.Local
