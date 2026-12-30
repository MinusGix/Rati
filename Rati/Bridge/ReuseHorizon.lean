/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.LemmaReuse

/-!
# Can the mean reuse horizon determine whether to buy?

A decision precedes a random future workload. Each possible workload has
a horizon `h` and a signed gross gain `g` before a single setup charge.
The decoder sees only the mean horizon. We ask when it can choose optimally
for every distribution of workloads and every nonnegative setup price.
-/

namespace Rati.Bridge.ReuseHorizon

open Rati.Bridge.LemmaReuse Rati.Learning

variable {H : Type} [Fintype H] (h g : H → ℚ)

/-- Given one profitable workload, equal mean horizons must give equal
expected gains, even for two laws under which buying would always lose.
Mixing both with the same profitable workload exposes the difference. -/
theorem expect_eq (ok : Decides (fun μ : ProbDist H ℚ => μ.expect g) (fun μ => μ.expect h))
    {i : H} (good : 0 < g i) (μ ν : ProbDist H ℚ) (same : μ.expect h = ν.expect h) :
    μ.expect g = ν.expect g := by
  classical
  obtain ⟨t, ht, ht', gain⟩ := exists_positive_mix good (μ.expect g)
  let mix (ρ : ProbDist H ℚ) := ProbDist.mix t ht.le ht' (.dirac i) ρ
  have eq : (mix μ).expect h = (mix ν).expect h := by
    simp only [mix, ProbDist.expect_mix, same]
  have pos : 0 < (mix μ).expect g := by
    simpa only [mix, ProbDist.expect_mix, ProbDist.expect_dirac] using gain
  have hit := ok.equal (x := mix μ) (y := mix ν) eq pos
  simp only [mix, ProbDist.expect_mix] at hit
  exact mul_left_cancel₀ ht.ne' (add_left_cancel hit)

/-- A point mass at an intermediate horizon has the same mean as some
lottery over the shortest and longest horizons. Matching all such lotteries
forces a common affine gain, including on repeated horizons. -/
theorem mean_determines_gain_iff :
    (∀ μ ν : ProbDist H ℚ, μ.expect h = ν.expect h → μ.expect g = ν.expect g) ↔
      ∃ a b : ℚ, ∀ i, g i = a * h i + b := by
  classical
  constructor
  · intro equal
    by_cases live : Nonempty H
    · obtain ⟨l, _, lo⟩ := Finset.exists_min_image Finset.univ h
        (Finset.univ_nonempty_iff.mpr live)
      obtain ⟨u, _, hi⟩ := Finset.exists_max_image Finset.univ h
        (Finset.univ_nonempty_iff.mpr live)
      rcases (lo u (Finset.mem_univ _)).eq_or_lt with flat | gap
      · refine ⟨0, g l, fun i => ?_⟩
        have same : h i = h l :=
          le_antisymm ((hi i (Finset.mem_univ _)).trans_eq flat.symm) (lo i (Finset.mem_univ _))
        simpa using equal (.dirac i) (.dirac l) (by simpa using same)
      let a := (g u - g l) / (h u - h l)
      have pos := sub_pos.mpr gap
      have slope : a * (h u - h l) = g u - g l := div_mul_cancel₀ _ pos.ne'
      refine ⟨a, g l - a * h l, fun i => ?_⟩
      let t := (h i - h l) / (h u - h l)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (lo i (Finset.mem_univ _))) pos.le
      have ht' : t ≤ 1 :=
        (div_le_one pos).mpr (sub_le_sub_right (hi i (Finset.mem_univ _)) _)
      have weight : t * (h u - h l) = h i - h l := div_mul_cancel₀ _ pos.ne'
      have eq := equal (.dirac i) (ProbDist.mix t ht ht' (.dirac l) (.dirac u)) (by
        simp only [ProbDist.expect_mix, ProbDist.expect_dirac]
        linarith)
      simp only [ProbDist.expect_dirac, ProbDist.expect_mix] at eq
      calc
        g i = g l + t * (g u - g l) := by rw [eq]; ring
        _ = g l + a * (h i - h l) := by rw [← slope, ← weight]; ring
        _ = a * h i + (g l - a * h l) := by ring
    · exact ⟨0, 0, fun i => (live ⟨i⟩).elim⟩
  · rintro ⟨a, b, affine⟩ μ ν same
    rw [μ.expect_congr affine, ν.expect_congr affine]
    simp only [ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_const, same]

/-- Exact criterion for using just expected length. If no workload has
positive gross gain, passing is always optimal. Otherwise the gain must be
affine in length, with no sign restriction on its slope or intercept. -/
theorem decides_iff :
    Decides (fun μ : ProbDist H ℚ => μ.expect g) (fun μ => μ.expect h) ↔
      (∀ i, g i ≤ 0) ∨ ∃ a b : ℚ, ∀ i, g i = a * h i + b := by
  constructor
  · intro ok
    by_cases bad : ∀ i, g i ≤ 0
    · exact Or.inl bad
    push Not at bad
    obtain ⟨i, good⟩ := bad
    exact Or.inr ((mean_determines_gain_iff h g).mp (expect_eq h g ok good))
  · rintro (bad | ⟨a, b, affine⟩) setup hs
    · refine ⟨fun _ => false, fun μ => ?_⟩
      have nonpos : μ.expect g ≤ 0 := by simpa using μ.expect_mono bad
      exact nonpos.trans hs
    · refine ⟨fun x => decide (setup ≤ a * x + b), fun μ => ?_⟩
      simp only [μ.expect_congr affine, ProbDist.expect_add, ProbDist.expect_const_mul,
        ProbDist.expect_const, Optimal, decide_eq_true_eq]
      split
      · assumption
      · exact le_of_not_ge ‹_›

/-- All possible expected gross gains at a specified mean horizon. -/
def gainsAt (m : ℚ) : Set ℚ :=
  {v | ∃ μ : ProbDist H ℚ, μ.expect h = m ∧ μ.expect g = v}

variable {a b m t : ℚ} {i j : H}

/-- Mixing two workloads on a line attains the line at the mixed horizon. -/
theorem tight_mix [DecidableEq H] (left : g i = a * h i + b) (right : g j = a * h j + b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (mean : (1 - t) * h i + t * h j = m) :
    let μ : ProbDist H ℚ := .mix t ht ht' (.dirac i) (.dirac j)
    μ.expect h = m ∧ μ.expect g = a * m + b := by
  simp only [ProbDist.expect_mix, ProbDist.expect_dirac, mean, true_and, left, right]
  rw [← mean]
  ring

/-- A common affine upper bound touching both workloads certifies the exact
maximum at every mean between their horizons. -/
theorem sharp_upper (upper : ∀ k, g k ≤ a * h k + b)
    (left : g i = a * h i + b) (right : g j = a * h j + b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (mean : (1 - t) * h i + t * h j = m) :
    IsGreatest (gainsAt h g m) (a * m + b) := by
  classical
  refine ⟨⟨_, tight_mix h g left right ht ht' mean⟩, ?_⟩
  rintro _ ⟨μ, hm, rfl⟩
  simpa only [ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_const, hm]
    using μ.expect_mono upper

/-- An affine lower bound with the same contact condition certifies the
minimum, which determines whether buying pays for every law at this mean. -/
theorem sharp_lower (lower : ∀ k, a * h k + b ≤ g k)
    (left : g i = a * h i + b) (right : g j = a * h j + b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (mean : (1 - t) * h i + t * h j = m) :
    IsLeast (gainsAt h g m) (a * m + b) := by
  classical
  refine ⟨⟨_, tight_mix h g left right ht ht' mean⟩, ?_⟩
  rintro _ ⟨μ, hm, rfl⟩
  simpa only [ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_const, hm]
    using μ.expect_mono lower

end Rati.Bridge.ReuseHorizon
