/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedRecords

/-! # The full reward-weighted score distribution at all thresholds -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory

def combinedCDF (j ρ p x : ℝ) :=
  let z := combinedShare j ρ p
  (1 - z) * powerCDF ((p + 1) / 2) x + z * powerCDF (1 / 2) x

theorem full_events (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    {ε : ℝ} (he : 0 < ε) :
    let V := adjustedAtom D R S
    ∀ᶠ n in atTop, ∀ G : Set Ω, MeasurableSet G →
      let z := combinedShare (atomPrecision D V n) (S n) p
      |massShare P (fullReport D Y R S p n) G -
        ((1 - z) * massShare P (momentReport D Y V p n) G +
          z * massShare P (momentReport D Y V 0 n) G)| < ε := by
  intro V
  filter_upwards [full_retention hx hd ht h hs hp he] with n hn G hG
  dsimp only
  rw [massShare_eq P _ hG, massShare_eq P _ hG, massShare_eq P _ hG]
  exact hn _ (Retention.event hG)

theorem full_score (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    {ε : ℝ} (he : 0 < ε) :
    let V := adjustedAtom D R S
    ∀ᶠ n in atTop, ∀ x : ℝ,
      |massShare P (fullReport D Y R S p n) (eventScore D Y V n x) -
        combinedCDF (atomPrecision D V n) (S n) p x| < ε := by
  intro V
  have h₁ := (score_distribution hx hd ht h hp.le).uniform
  have h₂ := (score_distribution hx hd ht h le_rfl).uniform
  have hm := (score_tracks hx hd (h.window ht) id (Set.univ : Set ℝ)).measurable
  filter_upwards [full_events hx hd ht h hs hp (half_pos he), (h.window ht).basic, hs,
    Metric.tendstoUniformly_iff.mp h₁ _ (half_pos he),
    Metric.tendstoUniformly_iff.mp h₂ _ (half_pos he)] with n hn hj hs' h₃ h₄ x
  have hz := combinedShare_mem (zero_lt_one.trans hj.2.1) hs' hp
  have h₅ := h₃ x
  have h₆ := h₄ x
  rw [Real.dist_eq] at h₅ h₆
  rw [zero_add] at h₆
  have hh := mix_close hz h₅ h₆
  have hl := hn (eventScore D Y V n x) (measurableSet_le (hm n) measurable_const)
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hl hh).trans_eq (add_halves _))

theorem full_score_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    {X : ℕ → ℝ} (hx' : Tendsto X atTop (𝓝 x)) (hx₀ : x ∈ Icc (0 : ℝ) 1)
    (hz : Tendsto (fun n => combinedShare (atomPrecision D (adjustedAtom D R S) n) (S n) p)
      atTop (𝓝 c)) :
    Tendsto (fun n => massShare P (fullReport D Y R S p n)
      (eventScore D Y (adjustedAtom D R S) n (X n))) atTop
      (𝓝 ((1 - c) * x ^ ((p + 1) / 2) + c * √x)) := by
  let V := adjustedAtom D R S
  have hc : Continuous clipUnit := by unfold clipUnit; fun_prop
  have ht' : Tendsto (fun n => clipUnit (X n)) atTop (𝓝 x) := by
    simpa only [Function.comp_def, clipUnit_eq hx₀] using (hc.tendsto x).comp hx'
  have h₁ := (hz.const_sub 1).mul (ht'.rpow_const (p := (p + 1) / 2) (Or.inr (by positivity)))
  have h₂ := hz.mul ht'.sqrt
  have he : Tendsto (fun n => massShare P (fullReport D Y R S p n) (eventScore D Y V n (X n)) -
      combinedCDF (atomPrecision D V n) (S n) p (X n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [full_score hx hd ht h hs hp hε] with n hn
    rw [Real.dist_eq, sub_zero]
    exact hn _
  have hh : Tendsto (fun n => combinedCDF (atomPrecision D V n) (S n) p (X n)) atTop
      (𝓝 ((1 - c) * x ^ ((p + 1) / 2) + c * √x)) := by
    simpa only [combinedCDF, powerCDF, Real.sqrt_eq_rpow, V] using h₁.add h₂
  simpa only [sub_add_cancel, zero_add] using he.add hh

theorem full_share_one (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hp : 0 < p)
    (hs : Tendsto (fun n => rewardRadius (atomPrecision D V n) ^ p / S n) atTop (𝓝 0))
    (hs' : ∀ᶠ n in atTop, 0 < S n) :
    Tendsto (fun n => combinedShare (atomPrecision D V n) (S n) p) atTop (𝓝 1) := by
  have hh := (((hs.div_const (p + 1)).mul_const p).add_const 1).inv₀
    (by simp : (0 : ℝ) / (p + 1) * p + 1 ≠ 0)
  simp only [zero_div, zero_mul, zero_add, inv_one] at hh
  refine hh.congr' ?_
  filter_upwards [(h.window ht).basic, hs'] with n hn hi
  rw [combinedShare_eq (zero_lt_one.trans hn.2.1), inv_eq_one_div]
  have hj := zero_lt_one.trans hn.2.1
  have hw : 0 < rewardRadius (atomPrecision D V n) := by unfold rewardRadius; positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp

end Rati.SLT.DiscountProbe.Local
