/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagBand157
import Rati.Condensation.ParityFlagBand158956
import Rati.Condensation.ParityFlagBand162
import Rati.Condensation.ParityFlagBand190
import Rati.Condensation.ParityPartner

/-!
# Noisy parity with arbitrary finite independent masks

Four closed subdivisions cover the whole middle interval, including
both endpoints. The low and high noise arguments finish the
proof for all noise levels. The value, threshold, and classification
below use no hypothesis about the tables or prices.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

namespace Weak.FlagBound.Check

theorem middle_window : Window 0.157 0.3 :=
  calc
    Window 0.157 0.158956 := band157
    Window 0.158956 0.162 := band158956
    Window 0.162 0.19 := band162
    Window 0.19 0.3 := band190

end Weak.FlagBound.Check

/-- The label test on the entire middle interval, including the crossing. -/
theorem middleFlags : MiddleFlags := by
  intro n lo hi
  exact Weak.FlagBound.Check.middle_window n ⟨lo.le,by linarith only [hi]⟩

theorem tiesOnFour (n : Noise) : TiesOnFour n := middleFlags.all n

/-- Classification of every minimizing system of records, including
arbitrary hidden randomness on a finite extension of the observations. -/
theorem fullSolution (n : Noise) : FullSolution n := TiesOnFour.solution (tiesOnFour n)

/-- The minimum over all finite independent private masks is the scalar pin. -/
theorem optimum_eq_pinScore (n : Noise) : optimum n = pinScore n := (fullSolution n).1

/-- Direct converse for any decodable records. -/
theorem pinScore_le {U V E : Type} [Fintype U] [Fintype V] [Fintype E] {n : Noise}
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a) :
    pinScore n ≤ worst ρ (fun i => obs i ∘ proj) a :=
  (optimum_eq_pinScore n).symm.trans_le (optimum_le push dec)

/-- A scalar maximum with the masks and all records eliminated. -/
theorem optimum_greatest (n : Noise) :
    IsGreatest {t ∈ budgets n | balancedInfo n t ≤ log 2 - binEntropy n.p} (optimum n) := by
  rw [optimum_eq_pinScore]
  have h := pinScore_budget n
  exact ⟨⟨h,(le_pinScore_iff n h).mp le_rfl⟩,fun _ ht => (le_pinScore_iff n ht.1).mpr ht.2⟩

/-- Each mask needs at most two values if the two laws may differ. -/
theorem optimum_binary (n : Noise) :
    ∃ (μ ν : Law Bool) (s : World Bool Bool → Bool × Bool),
      Decodes obs (raw obs s) ∧ worst (law n μ ν) obs (raw obs s) = optimum n := by
  rw [optimum_eq_pinScore]
  exact pinScore_binary n

theorem fourReportBound : FourReportBound := (pinScore_all_iff.mp optimum_eq_pinScore).1

/-- Strict improvement is possible precisely above the unique crossing. -/
theorem helps_iff (n : Noise) : Helps n ↔ star.p < n.p := sharp_iff.mp fourReportBound n

theorem optimum_eq_target_iff (n : Noise) : optimum n = n.target ↔ n.p ≤ star.p :=
  optimum_eq_iff n fourReportBound

theorem attains_iff {n : Noise} {U V : Type} [Fintype U] [Fintype V]
    {μ : Law U} {ν : Law V} : Weak.Attains n μ ν ↔ n.p ≤ star.p ∨ Weak.Fits n μ ν :=
  TiesOnFour.mask_iff (tiesOnFour n)

/-- The point where the optimizer changes is the unique global maximum. -/
theorem peak (n : Noise) :
    optimum n ≤ binEntropy star.p / 2 ∧ (optimum n = binEntropy star.p / 2 ↔ n.p = star.p) := by
  rw [optimum_eq_pinScore]
  exact pinScore_peak n

end Rati.Condensation.NoisyParity.Masks
