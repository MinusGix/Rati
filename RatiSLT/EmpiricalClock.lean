/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WeightedScore
import RatiSLT.AdaptiveRecovery
import Rati.Learning.SelfNormalizedLimit

/-! # Realized squared scores under adaptive probes

Divide each centered score increment by two to bound it by one.
The resulting clock is two plus a quarter of realized quadratic
variation. It grows on precisely the paths with unbounded strength.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Real
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H G : ProbePlan}
  {u v c b θ : ℝ} {n i k : ℕ} {ω : Ω}
variable {B : Weight}
open Finset
open SelfNormalized

def innovation (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  scoreTerm (H.pick i (history X i ω)) u (X i ω) / 2

def realizedClock (H : ProbePlan) (u : ℝ) (n : ℕ) (a : Row n) :=
  2 + ∑ i, (scoreTerm (H.probes a i) u (a i) / 2) ^ 2

def realizedValue (H : ProbePlan) (u : ℝ) (n : ℕ) (a : Row n) :=
  H.residual u n a / 2 / √(H.realizedClock u n a)

theorem innovation_sum (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    (∑ i ∈ range n, H.innovation u X ω i) = H.scorePath u X n ω / 2 := by
  induction n with
  | zero => simp [scorePath, residual, score]
  | succ n ih => rw [sum_range_succ, ih, score_succ, add_div, innovation]

theorem realizedClock_eq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    H.realizedClock u n (history X n ω) = SelfNormalized.clock (H.innovation u X ω) n := by
  unfold realizedClock SelfNormalized.clock
  exact congrArg (2 + ·) (Fin.sum_univ_eq_sum_range (fun i => H.innovation u X ω i ^ 2) n)

theorem realizedValue_eq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    H.realizedValue u n (history X n ω) = value (H.innovation u X ω) n := by
  rw [realizedValue, realizedClock_eq, value, innovation_sum]
  rfl

theorem innovation_le (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    |H.innovation u X ω i| ≤ |H.pick i (history X i ω)| := by
  rw [innovation, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
    div_le_iff₀ zero_lt_two, mul_comm]
  exact scoreTerm_bound _ _ _

theorem Bounded.innovation_bounded (hb : H.Bounded) (u : ℝ) (X : ℕ → Ω → Bool)
    (ω : Ω) (i : ℕ) : |H.innovation u X ω i| ≤ 1 :=
  (H.innovation_le u X ω i).trans (hb _ _)

theorem Bounded.clock_lower (hb : H.Bounded) (hu : |u| ≤ 1) (X : ℕ → Ω → Bool)
    (ω : Ω) (n : ℕ) :
    (curvature / 2) ^ 2 * strength (H.designs X ω n) ≤
      SelfNormalized.clock (H.innovation u X ω) n := by
  rw [designs_eq, strength_cumulative, mul_sum, SelfNormalized.clock]
  refine le_trans (sum_le_sum ?_) (le_add_of_nonneg_left zero_le_two)
  intro i _
  rw [← mul_pow, realized, innovation, sq_le_sq, abs_mul, abs_div, abs_div,
    abs_of_pos curvature_pos, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (scoreTerm_lower hu (hb _ _) _) (abs_nonneg _)

theorem clock_upper (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    SelfNormalized.clock (H.innovation u X ω) n ≤ H.timePath X n ω := by
  rw [timePath_eq, strength_cumulative, SelfNormalized.clock]
  exact add_le_add le_rfl (sum_le_sum fun i _ => sq_le_sq.mpr (H.innovation_le u X ω i))

theorem Bounded.realized_grows (hb : H.Bounded) (hu : |u| ≤ 1) (X : ℕ → Ω → Bool) (ω : Ω) :
    Tendsto (SelfNormalized.clock (H.innovation u X ω)) atTop atTop ↔ H.Growing X ω := by
  refine ⟨tendsto_atTop_mono (H.clock_upper u X ω), fun ht => ?_⟩
  have he := (cumulative_diverges_iff _).mpr ((H.growing_iff X ω).mp ht)
  exact tendsto_atTop_mono (hb.clock_lower hu X ω)
    (he.const_mul_atTop (pow_pos (half_pos curvature_pos) 2))


def innovationTransform (H : ProbePlan) (u : ℝ) (k : ℕ) : Weight :=
  fun i a => (curvature * H.realizedValue u i a) ^ k / √(H.realizedClock u i a) / 2

theorem innovationTransform_eq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (k : ℕ) :
    H.weightedIncrement u (H.innovationTransform u k) X =
      fun ω => transform curvature (H.innovation u X ω) k := by
  funext ω i
  rw [weightedIncrement, innovationTransform, realizedClock_eq, realizedValue_eq,
    transform, SelfNormalized.jump, innovation]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.innovation_bound (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    LineBound P curvature (H.innovation u X) := by
  have he : H.innovation u X = H.weightedIncrement u (fun _ _ => 1 / 2) X := by
    funext ω i
    rw [innovation, weightedIncrement]
    ring
  rw [he]
  exact hx.weighted_bound hb hu _

theorem Follows.ae_normal_innovation (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, H.Growing X ω → NormalPath (H.innovation u X ω) curvature := by
  have hm (k : ℕ) : LineBound P curvature
      (fun ω => transform curvature (H.innovation u X ω) k) := by
    rw [← innovationTransform_eq]
    exact hx.weighted_bound hb hu _
  filter_upwards [ae_normal_path curvature_pos.ne' (hb.innovation_bounded u X)
    (hx.innovation_bound hb hu) hm] with ω hh hg
  exact hh ((hb.realized_grows hu X ω).mpr hg)

end Rati.SLT.DiscountProbe.ProbePlan
