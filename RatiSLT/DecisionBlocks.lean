/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionClocks
import RatiSLT.EndpointDecisions

/-! # Windows that dominate even logarithmic Fisher time

Take every window far enough to make the weight before its start
at most 1/(j+1) of the weight before its end. The block indices
depend on the path. The information thresholds are chosen before
any observations or probes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation Rati.Learning.Tube
open MeasureTheory Filter Set Real
open scoped Topology

variable {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {u : ℝ}
  {w U V : ℕ → ℝ}
open ProductModel ProductModel.Edge SignRule
variable {μ : Measure ℝ} {g : ℝ → ℝ} {r a b c ε t : ℝ} {j n : ℕ}
  {A : Blocks}

def lastLevel (j : ℕ) (s : ℝ) :=
  max s (4 * Real.exp ((s + 1) * (j + 1)) / curvature)

def longWindow (j : ℕ) (s : ℝ) := lastLevel j s + 1

theorem lastLevel_bound (hs : lastLevel j a ≤ b) (hb : 0 < b) :
    a + 1 ≤ bandError j * log (curvature * b / 4) := by
  have hh := (div_le_iff₀ curvature_pos).mp (le_trans (le_max_right _ _) hs)
  have hp := curvature_pos
  have he : Real.exp ((a + 1) * (j + 1)) ≤ curvature * b / 4 := by
    linarith only [hh]
  rw [bandError, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact (Real.le_log_iff_exp_le (by positivity)).mpr he

structure Spans (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (B : ConcentrationBands μ longWindow) (A : Blocks) : Prop where
  during : ∀ j, ∀ n ∈ Icc (A.start j) (A.finish j), H.timePath X n ω ∈ B.window j
  first : ∀ j, H.timePath X (A.start j) ω ≤ B.start j + 1
  last : ∀ j, lastLevel j (B.start j) ≤ H.timePath X (A.finish j) ω

theorem SignalPath.spans (h : H.SignalPath u X ω) (B : ConcentrationBands μ longWindow) :
    ∃ A, H.Spans X ω B A := by
  choose i hi using fun j => exists_hit h.grow (B.start j)
  choose k hk using fun j => exists_hit h.grow (lastLevel j (B.start j))
  have he (j : ℕ) : B.start j ≤ lastLevel j (B.start j) := le_max_left _ _
  have hb (j : ℕ) : 2 ≤ B.start j := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (B.late j)
  have hm (j : ℕ) : H.timePath X (k j) ω ≤ windowEnd longWindow j (B.start j) :=
    (h.bounded.overshoot ((hb j).trans (he j)) (hk j)).trans (le_max_right _ _)
  have ho (j : ℕ) : i j ≤ k j :=
    le_of_not_gt fun hl => ((hi j).2 _ hl).not_ge ((he j).trans (hk j).1)
  have ht : StrictMono k := by
    refine strictMono_nat_of_lt_succ fun j => lt_of_not_ge fun hl => ?_
    have hl' := (hm j).trans_lt (B.separate j)
    exact hl'.not_ge ((he (j + 1)).trans ((hk (j + 1)).1.trans (H.time_mono X ω hl)))
  refine ⟨⟨i, k, ho, ht⟩, fun j n hn => ?_, fun j => h.bounded.overshoot (hb j) (hi j),
    fun j => (hk j).1⟩
  exact ⟨(hi j).1.trans (H.time_mono X ω hn.1), (H.time_mono X ω hn.2).trans (hm j)⟩

variable {B : ConcentrationBands μ longWindow}

theorem Spans.dominates (h : H.Spans X ω B A) (hw : H.DecisionWeights X ω w) :
    A.Dominates w := by
  obtain ⟨U, hc, ht, hu, hl⟩ := hw
  refine ⟨ht.toWeights, squeeze_zero' (Eventually.of_forall fun j =>
    div_nonneg (mass_nonneg ht.nonneg _) (mass_nonneg ht.nonneg _)) ?_ bandError_zero⟩
  filter_upwards [A.strict.tendsto_atTop.eventually (hl.and ht.positive)] with j hj
  refine ht.early hc (A.ordered j) ?_ hj.2
  have hh := lastLevel_bound (h.last j) (zero_lt_two.trans_le (H.time_ge _ _ _))
  exact (hu _).trans ((h.first j).trans (hh.trans
    (mul_le_mul_of_nonneg_left hj.1 (bandError_pos j).le)))

end Rati.SLT.DiscountProbe.ProbePlan
