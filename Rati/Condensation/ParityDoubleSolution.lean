/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDoubleBonus
import Rati.Condensation.ParityDoubleFlags

/-!
# Two pairs already beat all optimal one-pair systems
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Double
open Real Set TwoReader Masks Rati.Learning

open Priority Weak
variable (n : Noise)

/-- In the upper regime, intensify the flags on one position and leave
the other silent. Two identical binary laws now suffice. -/
theorem high (hi : star.p < n.p) : Improves n := by
  let r := Risk.second n
  let q := Risk.first n
  let s := boost r
  have root := pinScore_pinned n hi.le
  have lo : 0.158 ≤ n.p := by linarith only [Trial.peak_precise.2.1,hi]
  have lt : q < r := root.biases.2.1
  have pos : 0 < r := root.biases.1.trans lt
  have limit : r ≤ 0.148 :=
    (marks_le_star hi.le).2.trans (by linarith only [Trial.peak_marks_precise.2.2])
  have hr : r ∈ Ioc (0 : ℝ) 0.15 := ⟨pos,Risk.small hi.le⟩
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨(by linarith only [pos,(boost_mem hr).1] :
    0 < boost r),(boost_mem hr).2⟩
  refine ⟨toss s hs,Pair,inferInstance,announce,fun _ => report,
    by norm_num [Pair],?_,fun i => ?_⟩
  · rw [Masks.optimum_eq_pinScore]
    apply (announce_bound n hs).trans_lt
    have l := side_boost n lo (r := r) ⟨pos,limit⟩ lt.le
    have j := joint_boost n lo hr lt
    exact max_lt (l.trans_eq (congrArg (2 * ·) root.costs.1))
      (j.trans_eq (congrArg (2 * ·) root.costs.2.2))
  rw [announce_mistakes,Distortion.onePairFloor,ite_eq_right hi.not_ge,
    Risk.pinned,(Risk.formula _ _ _).2]
  have small : r ≤ corr n := by
    have h : r < 0.4 * corr n := Risk.below_corr hi.le
    linarith only [h,corr_pos n]
  change 1 - (1-n.p)*boost r*(2-boost r)/2 < 2*((1-r-(1-2*n.p)*q+(1-n.p)*q*r)/2)
  linarith only [boost_gain n hr lt.le small]

/-- At every interior noise, two pairs suffice to strictly beat
all optimal one-pair records in cost and both forecasts. -/
theorem improves : Improves n :=
  (le_or_gt n.p star.p).elim (low n) (high n)

/-- One concrete two-position system against every one-position optimum,
including hidden extensions, arbitrary finite independent private masks,
and both solutions at the crossing. Each shorter prediction may use any
decoder, even for the more predictable of the two reports. -/
theorem beats_all :
    ∃ (w : Law Bool) (B : Type) (_ : Fintype B) (s : Masked → B)
      (d : Bool → B → Fin 2 → Bool),
      Fintype.card B ≤ 5 ∧ Decodes view (raw view s) ∧
      worst (experiment n w) view (raw view s) < 2 * optimum n ∧
      ∀ {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
        {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → Masks.World U V}
        {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B},
        ρ.Push (Masks.law n μ ν) proj →
        Decodes (fun i => Masks.obs i ∘ proj) a →
        worst ρ (fun i => Masks.obs i ∘ proj) a = optimum n →
        ∀ i j (g : Y Finset.univ → Bool),
          (experiment n w).mistakes (bits i) s (d i) <
            2 * ρ.error (Masks.parity j ∘ proj) (a Finset.univ) g := by
  obtain ⟨w,B,b,s,d,card,cost,errors⟩ := improves n
  refine ⟨w,B,b,s,d,card,raw_decodes view s,?_,?_⟩
  · rw [raw_worst]
    exact cost
  intro U V E u v e μ ν ρ proj Y a push dec opt i j g
  exact (errors i).trans_le (mul_le_mul_of_nonneg_left
    (Distortion.optimal_floor n push dec opt j g) zero_le_two)

end Rati.Condensation.NoisyParity.Words.Double
