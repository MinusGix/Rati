/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.NormalizedContrast

/-! # The sharp reward tradeoff through both prior transitions

At fixed retained non-null share, optimize the difference from the
retained reward share. The score cutoff is sharp at every latent
prior sequence in the adjusted dominant-atom regime.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {ε : ℝ}

private theorem mix_upper {a b x y m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (hx : x ≤ a + ε) (hy : y ≤ b + ε) :
    (1 - m) * x + m * y ≤ (1 - m) * a + m * b + ε := by
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hm.2),
    mul_le_mul_of_nonneg_left hy hm.1]

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem gain_upper (hp : 0 < p) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      scaledGain P (signalReport D Y R S 0 n) (fullReport D Y R S p n) (gainScale D R S p n) u ≤
        gainCurve p (gainWeight D R S p n) (weightedMean P u (signalReport D Y R S 0 n)) + ε := by
  let a := ε / 3
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ, hd', hm⟩ := (gain_family hp).uniform ha
  have hl := branch_lorenz hx hd ht h hs le_rfl hp
  have ht' := hl.lower ha
  simp only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num), zero_add, div_one] at ht'
  filter_upwards [gain_approx hx hd ht h hs hp ha, logContrast_upper hx hd ht h hs ha,
    hl.order, ht', nonnull_close hx hd ht h hs hd', entropyWeight_valid ht h hs hp,
    original_pos h hs, hs] with n hh hu' ho hr hg hw hn hi u hu
  let m := gainWeight D R S p n
  let b := weightedMean P u (branchWeight D Y R S 0 n)
  let c := weightedMean P u (signalReport D Y R S 0 n)
  have h₁ : branchGain P D Y R S p n u ≤ powerDeficit p b + a := by
    unfold branchGain powerDeficit b
    linarith only [hr u hu]
  have h₂ : (1 - m) * branchGain P D Y R S p n u + m * logContrast P D Y R S n u ≤
      gainCurve p m b + a := mix_upper hw h₁ (hu' u hu)
  have h₃ : |gainCurve p m b - gainCurve p m c| < a :=
    hm _ hw _ hw _ (ho.first.mem hu) _ ((signal_weight (hx n) hn.le hi le_rfl).mem hu)
      (by simpa using hd') (by rw [abs_sub_comm]; exact hg _ hu)
  have h₄ :
      scaledGain P (signalReport D Y R S 0 n) (fullReport D Y R S p n) (gainScale D R S p n) u -
      ((1 - m) * branchGain P D Y R S p n u + m * logContrast P D Y R S n u) < a :=
    (abs_lt.mp (hh u hu)).2
  change _ ≤ gainCurve p m c + ε
  linarith only [h₂, (abs_lt.mp h₃).2, h₄, show 3 * a = ε by unfold a; ring]

theorem gain_attained (hp : 0 < p) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ Icc (0 : ℝ) 1,
      let u := gainCut D Y R S n b
      |weightedMean P u (signalReport D Y R S 0 n) - b| < ε ∧
      |scaledGain P (signalReport D Y R S 0 n) (fullReport D Y R S p n) (gainScale D R S p n) u -
        gainCurve p (gainWeight D R S p n) b| < ε := by
  have ha := half_pos he
  filter_upwards [branch_cut_uniform hx hd ht h hs hp (half_pos ha),
    logContrast_cut hx hd ht h hs ha, nonnull_close hx hd ht h hs ha,
    gain_approx hx hd ht h hs hp ha, entropyWeight_valid ht h hs hp] with n ho hl hn hh hw b hb
  let u := gainCut D Y R S n b
  obtain ⟨hu, h₁, h₂⟩ := ho _ hb
  have h₃ : |branchGain P D Y R S p n u - powerDeficit p b| < ε / 2 := by
    rw [branchGain, powerDeficit, sub_sub_sub_comm]
    exact (abs_sub _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves _))
  have h₄ := mix_close hw h₃ (hl b hb)
  constructor
  · exact (abs_sub_le _ (weightedMean P u (branchWeight D Y R S 0 n)) _).trans_lt
      ((add_lt_add (hn u hu) (h₁.trans (half_lt_self ha))).trans_eq (add_halves _))
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hh u hu) h₄).trans_eq (add_halves _))

/-- The optimal tradeoff at the first nonzero order, including the entropy regime. -/
theorem reward_tradeoff (hp : 0 < p) :
    ScaledTradeoff P atTop (signalReport D Y R S 0) (fullReport D Y R S p)
      (gainScale D R S p) (gainWeight D R S p) (gainCurve p) (gainCut D Y R S) := by
  refine ⟨gain_family hp, ?_, ?_, ?_, entropyWeight_valid ht h hs hp, ?_,
    fun he => gain_upper hx hd ht h hs hp he, fun he => gain_attained hx hd ht h hs hp he⟩
  · filter_upwards [original_pos h hs, hs] with n hn hi
    exact signal_weight (hx n) hn.le hi le_rfl
  · filter_upwards [original_pos h hs, hs] with n hn hi
    exact reward_weight (hx n) hn.le hi hp.le
  · filter_upwards [cutoff_valid ht h hs, hs] with n hn hi
    exact contrastScale_pos hn.1 hi hp
  filter_upwards [(branch_lorenz hx hd ht h hs le_rfl hp).order] with n hn b _
  exact Retention.below hn.measurable _

end Rati.SLT.DiscountProbe.Local
