/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RandomPrice
import Rati.Learning.RareOverlap

/-! # Uniform contiguity on bounded neighborhoods of the truth

Any randomized event rare at x is uniformly rare at alternatives
within any fixed multiple of the resolution. A uniform second
moment of the likelihood ratio suffices. The bound may grow
arbitrarily fast with the chosen multiple.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {Y : ℕ → Type*} [∀ n, Fintype (Y n)]
    {P : ∀ n, LawFamily W (Y n)} {x : W} {K g : W → ℝ} {T : ℕ → ℝ}
open SampleConversion.Rare

def LocallyContiguous (P : ∀ n, LawFamily W (Y n)) (x : W)
    (K : W → ℝ) (T : ℕ → ℝ) : Prop :=
  ∀ f : ∀ n, Y n → ℝ, (∀ n y, f n y ∈ Icc (0 : ℝ) 1) →
    Tendsto (fun n => ((P n).law x).expect (f n)) atTop (𝓝 0) →
      ∀ a > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ w, K w ≤ a / T n →
        ((P n).law w).expect (f n) ≤ ε

theorem locallyContiguous_of_secondMoment (hp : ∀ n y, 0 < (P n).law x y)
    (hb : ∀ a > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n in atTop, ∀ w, K w ≤ a / T n →
      secondMoment ((P n).law w) ((P n).law x) ≤ B) :
    LocallyContiguous P x K T := by
  intro f hf ht a ha ε he
  obtain ⟨B, hB, hu⟩ := hb a ha
  let s := B / ε
  have hs : 0 < s := div_pos hB he
  filter_upwards [hu, ht.eventually (gt_mem_nhds (div_pos hB (pow_pos hs 2)))]
    with n hn hh w hw
  have h := test_secondMoment ((P n).law w) ((P n).law x) (hp n) (f n) (hf n) s
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * s)).mp
  rw [mul_assoc 2 s ε, show s * ε = B from div_mul_cancel₀ _ he.ne']
  linarith only [h, hn w hw, (lt_div_iff₀' (pow_pos hs 2)).mp hh]

theorem LocallyContiguous.uptake (h : LocallyContiguous P x K T)
    {d : ∀ n, Y n → ProbDist Bool ℝ}
    (hu : Tendsto (fun n => (P n).uptake (d n) x) atTop (𝓝 1)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ w, K w ≤ a / T n → 1 / 2 ≤ (P n).uptake (d n) w := by
  let f := fun n y => 1 - d n y true
  have he (n w) : ((P n).law w).expect (f n) = 1 - (P n).uptake (d n) w := by
    unfold f LawFamily.uptake
    rw [ProbDist.expect_sub, ProbDist.expect_const]
  have ht : Tendsto (fun n => ((P n).law x).expect (f n)) atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [sub_self] using hu.const_sub 1
  have hf (n y) : f n y ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((d n y).le_one true), sub_le_self _ ((d n y).nonneg true)⟩
  filter_upwards [h _ hf ht a ha _ (by norm_num : (0 : ℝ) < 1/2)] with n hn w hw
  have hh := hn w hw
  rw [he] at hh
  linarith only [hh]

end Rati.SLT.LawFamily
