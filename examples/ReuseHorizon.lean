import Rati.Bridge.ReuseHorizon

/-!
# Equal expected reuse, opposite purchases

Take the cumulative raw savings after each of the twenty targets in run 1
of the join follow-up. The comparison uses the simplified state on both routes, with
the helper on one. Every goal succeeded on both routes. Setup includes
the failed hint searches. These numbers are inputs to the calculation.
-/

namespace ReuseHorizonExamples

open Rati.Bridge.LemmaReuse Rati.Bridge.ReuseHorizon Rati.Learning

def horizon (i : Fin 20) : ℚ := i.val + 1

def gain : Fin 20 → ℚ :=
  ![201759, 403887, 605809, 808047, 843098, 881703, 920263, 1101393, 1277251, 1264327,
    1250575, 1435521, 1618548, 1607742, 1594175, 1533535, 1519856, 1508968, 1486372, 1460946]

def setup : ℚ := 1443914

def certain : ProbDist (Fin 20) ℚ := .dirac 12

def fair : ProbDist (Fin 20) ℚ :=
  .mix (1 / 2) (by norm_num) (by norm_num) (.dirac 5) (.dirac 19)

theorem equal_length : certain.expect horizon = 13 ∧ fair.expect horizon = 13 := by
  norm_num [certain, fair, ProbDist.expect_mix, horizon]

theorem net :
    certain.expect gain - setup = 174634 ∧ fair.expect gain - setup = -545179 / 2 := by
  norm_num [certain, fair, ProbDist.expect_mix, gain, setup]

/-- The observed price already forces opposite decisions. -/
theorem opposite (buy : Bool) :
    ¬ (Optimal (certain.expect gain) setup buy ∧ Optimal (fair.expect gain) setup buy) := by
  cases buy <;> norm_num [Optimal, certain, fair, ProbDist.expect_mix, gain, setup]

theorem insufficient :
    ¬ Decides (fun μ : ProbDist (Fin 20) ℚ => μ.expect gain) (fun μ => μ.expect horizon) := by
  intro ok
  obtain ⟨buy, good⟩ := ok setup (by norm_num [setup])
  exact opposite (buy 13) ⟨equal_length.1 ▸ good certain, equal_length.2 ▸ good fair⟩

theorem nonaffine : ¬ ∃ a b : ℚ, ∀ i, gain i = a * horizon i + b :=
  fun eq => insufficient ((decides_iff horizon gain).mpr (Or.inr eq))

/-- The line through horizons 9 and 13 bounds every gross saving above. -/
theorem upper (k : Fin 20) : gain k ≤ 341297 / 4 * horizon k + 2037331 / 4 := by
  fin_cases k <;> decide +kernel

/-- The line through 1 and 20 bounds every gross saving below. -/
theorem lower (k : Fin 20) : 1259187 / 19 * horizon k + 2574234 / 19 ≤ gain k := by
  fin_cases k <;> decide +kernel

/-- At the first threshold the best possible expected gross just covers setup. -/
theorem first_threshold : IsGreatest (gainsAt horizon gain (3738325 / 341297)) setup := by
  have hit := sharp_upper horizon gain (i := 8) (j := 12) (m := 3738325 / 341297)
    (t := 166663 / 341297) upper (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num [horizon])
  norm_num [setup] at hit ⊢
  exact hit

/-- At the second threshold even the worst expected gross covers setup. -/
theorem last_threshold : IsLeast (gainsAt horizon gain (1308428 / 66273)) setup := by
  have hit := sharp_lower horizon gain (i := 0) (j := 19) (m := 1308428 / 66273)
    (t := 1242155 / 1259187) lower (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num [horizon])
  norm_num [setup] at hit ⊢
  exact hit

end ReuseHorizonExamples
