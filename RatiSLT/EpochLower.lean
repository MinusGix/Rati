/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EpochStake

/-! # The divergent direction on disjoint information intervals

A stopped fund can make a large payment only at a high score.
The terminal value falls below half under the coarse upper
law. Thus a divergent crossing series forces large positive
excursions infinitely often.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {c z t b : ℝ}
open LogEpoch
variable {d x : ℝ} {Z : ℕ → ℝ}

namespace Epoch

structure Segment (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (j i k : ℕ) : Prop where
  bounded : H.Bounded
  large : 4096 ≤ LogEpoch.width j
  enter : Hit (fun n => H.timePath X n ω) (start j) i
  leave : Hit (fun n => H.timePath X n ω) (start (j + 1)) k
  coarse : ∀ m ≥ i, H.timePath X m ω ≤ start (j + 1) + 1 →
    H.scorePath 0 X m ω ^ 2 ≤ 120 * LogEpoch.width j * H.timePath X m ω

namespace Segment

variable {k : ℕ} (h : Segment H X ω j i k)
include h

theorem ordered : i ≤ k := le_of_not_gt fun he =>
  (h.enter.2 k he).not_ge ((start_strict.monotone (Nat.le_succ _)).trans h.leave.1)

theorem time_upper (hn : n ≤ k) : H.timePath X n ω ≤ start (j + 1) + 1 :=
  (H.time_mono X ω hn).trans (h.bounded.overshoot (start_ge _) h.leave)

theorem prefix_bound (n : ℕ) (hu : u ∈ Icc (lo (LogEpoch.width j)) (hi (LogEpoch.width j))) :
    let m := max i (min n k)
    (H.block (start j) (start (j + 1))).ratio u n (history X n ω) ≤
      Real.exp (H.scorePath 0 X m ω * u - H.timePath X m ω * u ^ 2 / 2 + 20) := by
  let m := max i (min n k)
  have hv := block_prefix (start_strict (Nat.lt_succ_self j)) h.enter h.leave n
  have ht := h.time_upper (show m ≤ k from max_le h.ordered (min_le_right _ _))
  rw [start_succ] at ht
  exact ratio_bound (h.bounded.block _ _) (one_le_width j) hu
    (h.bounded.overshoot (start_ge _) h.enter) (zero_le_two.trans (H.time_ge X i ω))
    (h.coarse i le_rfl (h.time_upper h.ordered)) ht hv.1 hv.2

theorem terminal (hn : k ≤ n) : fund H j n (history X n ω) ≤ 1 / 2 := by
  have ht := h.leave.1
  rw [start_succ] at ht
  have hp := lo_lt (width_pos j)
  rw [fund, window_zero]
  refine le_trans ?_ (LogTilt.mean_const (lo_pos _) hp (1 / 2)).le
  refine LogTilt.mono (lo_pos _) hp (continuous_ratio _ _) continuous_const fun u hu => ?_
  have he := h.prefix_bound n hu
  simp only [min_eq_right hn, max_eq_right h.ordered] at he
  exact he.trans (terminal_bound h.large hu ht (h.coarse k h.ordered (h.time_upper le_rfl)))

theorem crossing (hz : 0 < z)
    (hn : level (rate (LogEpoch.width j) z) ≤ fund H j n (history X n ω)) :
    ∃ m ∈ Icc i k, z * Real.sqrt (H.timePath X m ω) < H.scorePath 0 X m ω := by
  let m := max i (min n k)
  refine ⟨m, ⟨le_max_left _ _, max_le h.ordered (min_le_right _ _)⟩,
    lt_of_not_ge fun he => ?_⟩
  have ht := zero_lt_two.trans_le (H.time_ge X m ω)
  rw [fund, window_zero] at hn
  refine (level_lt (width_pos j) hz).not_ge (hn.trans (LogTilt.upper (lo_pos _)
    (lo_lt (width_pos j)) (Real.sqrt_pos.mpr ht) hz (continuous_ratio _ _) ?_))
  intro u hu
  refine (h.prefix_bound n hu).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_pow, Real.sq_sqrt ht.le]
  change H.scorePath 0 X m ω * u - H.timePath X m ω * u ^ 2 / 2 + 20 ≤ _
  rw [← mul_assoc z]
  exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_right he
    ((lo_pos _).le.trans hu.1)) le_rfl) le_rfl

end Segment
end Epoch

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Infinitely often a single observation count in the epoch
(possibly the one overrunning its end) beats the prescribed height. -/
theorem Follows.ae_epoch_crossings (hx : Follows P H 0 X) (hb : H.Bounded)
    (hz : ∀ᶠ j in atTop, 0 < Z j)
    (hs : ¬Summable fun j => rate (LogEpoch.width j) (Z j)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => H.timePath X n ω) atTop atTop →
      ∃ᶠ j in atTop, ∃ n, H.timePath X n ω ∈ Icc (start j) (start (j + 1) + 1) ∧
        Z j * Real.sqrt (H.timePath X n ω) < H.scorePath 0 X n ω := by
  filter_upwards [Epoch.recurrent hx hz hs, hx.ae_lil_upper] with ω he hu ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (coarse (hu ht) (fun n => H.time_ge X n ω))
  have hh := (width_top.eventually (eventually_ge_atTop 4096)).and
    (start_top.eventually (eventually_gt_atTop (H.timePath X N ω)))
  refine (he.and_eventually (hz.and hh)).mono fun j hj => ?_
  obtain ⟨ha, hz', hd, hn⟩ := hj
  obtain ⟨i, hi⟩ := exists_hit ht (start j)
  obtain ⟨k, hk⟩ := exists_hit ht (start (j + 1))
  have hm := H.time_mono X ω
  have hi' := (hi.before hm N).mp hn
  have seg : Epoch.Segment H X ω j i k :=
    ⟨hb, hd, hi, hk, fun m h => hN m (hi'.le.trans h) j⟩
  rcases ha with ⟨n, hn'⟩ | ha
  · obtain ⟨m, hm', hs'⟩ := seg.crossing hz' hn'
    exact ⟨m, ⟨hi.1.trans (hm hm'.1), seg.time_upper hm'.2⟩, hs'⟩
  obtain ⟨n, hn', hk'⟩ := (ha.and_eventually (eventually_ge_atTop k)).exists
  exact (hn'.not_ge (seg.terminal hk')).elim

/-- For an increasing boundary, charge the overrun to the right
endpoint of the next epoch. This multiplies the series by a constant
and removes two initial terms. -/
theorem Follows.ae_above (hx : Follows P H 0 X) (hb : H.Bounded)
    {B : ℝ → ℝ} (hm : MonotoneOn B (Ici b))
    (hz : ∀ᶠ t in atTop, 0 < B t) (hs : ¬Summable (cost B)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => H.timePath X n ω) atTop atTop →
      ∃ᶠ n in atTop, B (H.timePath X n ω) * Real.sqrt (H.timePath X n ω) <
        H.scorePath 0 X n ω := by
  let Z := fun j => B (start (j + 2))
  have hz' : ∀ᶠ j in atTop, 0 < Z j :=
    (start_top.comp (tendsto_add_atTop_nat 2)).eventually hz
  have hs' : ¬Summable fun j => rate (LogEpoch.width j) (Z j) := by
    intro h
    apply hs
    rw [← summable_nat_add_iff 2]
    refine (h.mul_left 4).congr fun j => ?_
    change 4 * rate (LogEpoch.width j) (Z j) = rate (LogEpoch.width (j + 2)) (Z j)
    rw [width_succ, width_succ, rate, rate]
    ring
  filter_upwards [hx.ae_epoch_crossings hb hz' hs'] with ω he ht
  intro hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  obtain ⟨j, ⟨n, ⟨h₁, h₂⟩, h₃⟩, h₄, h₅⟩ := ((he ht).and_eventually
    ((start_top.eventually (eventually_ge_atTop b)).and
      (start_top.eventually (eventually_gt_atTop (H.timePath X N ω))))).exists
  have hu : H.timePath X n ω ≤ start (j + 2) := h₂.trans (start_gap _)
  have hn' : N ≤ n := le_of_not_gt fun h => (h₅.trans_le h₁).not_ge (H.time_mono X ω h.le)
  exact hN n hn' (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (hm (h₄.trans h₁) ((h₄.trans h₁).trans hu) hu) (Real.sqrt_nonneg _)) h₃)

end Rati.SLT.DiscountProbe.ProbePlan
