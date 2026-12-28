/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RestartSupport
import Rati.Learning.ScoreCluster

/-! # Recurrent visits in raw score units

The iterated-logarithm excursions cross every curve a√t + b.
When the individual jumps vanish, the resulting crossings hit
arbitrarily small neighborhoods even before standardizing.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {S T D Y : ℕ → ℝ} {E : ℕ → Prop} {a b t u C K ε δ : ℝ} {f g : ℝ → ℝ}

theorem root_increment (ht : 0 < t) (hu : t ≤ u) (hv : u ≤ t + C) :
    |√u - √t| ≤ C / √t := by
  rw [abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt hu)), le_div_iff₀ (sqrt_pos.mpr ht)]
  linarith only [hv, sq_sqrt ht.le, sq_sqrt (ht.trans_le hu).le, mul_nonneg
    (sub_nonneg.mpr (sqrt_le_sqrt hu)) (sqrt_nonneg u)]

theorem slow_root (hc : Clock T) (a : ℝ) :
    SlowDrift (fun i => a * √(T i)) T := by
  intro C _ ε he
  have hh := (tendsto_sqrt_atTop.comp hc.grow).const_div_atTop (|a| * C)
  filter_upwards [hh.eventually (gt_mem_nhds he)] with i hi n hn hu
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left (root_increment (hc.pos i) (hc.mono hn) hu)
    (abs_nonneg _)).trans_lt ?_
  rwa [← mul_div_assoc]

theorem slow_steps (hc : Clock T) (hd : SlowDrift D T)
    (hs : Tendsto (fun n => |S (n + 1) - S n|) atTop (𝓝 0)) :
    Tendsto (fun n => |(S (n + 1) - D (n + 1)) - (S n - D n)|) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (abs_nonneg _),
    fun ε he => ?_⟩
  filter_upwards [hd 1 zero_lt_one _ (half_pos he),
    hs.eventually (gt_mem_nhds (half_pos he))] with i hi hu
  have hv := hi (i + 1) (Nat.le_succ i) (hc.step i)
  rw [abs_lt] at hu hv ⊢
  constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]

theorem local_returns (hh : Tendsto (fun n => |Y (n + 1) - Y n|) atTop (𝓝 0))
    (hl : ∃ᶠ i in atTop, Y i < a) (hu : ∃ᶠ i in atTop, a < Y i) (he : 0 < ε) :
    ∃ᶠ i in atTop, |Y i - a| < ε := by
  have hp := crossing (p := fun n => a < Y n) (hl.mono fun _ h => h.not_gt) hu
  refine (hp.and_eventually (hh.eventually (gt_mem_nhds he))).mono fun i hi => ?_
  rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hi.1.1))]
  linarith only [hi.1.2, hi.2, le_abs_self (Y (i + 1) - Y i)]

theorem above_offset (hl : HasLIL S T) (a b : ℝ) :
    ∃ᶠ n in atTop, b < S n - a * √(T n) := by
  refine ((hl.above_root (a + 1)).and_eventually
    ((tendsto_sqrt_atTop.comp hl.grow).eventually (eventually_gt_atTop b))).mono fun n hn => ?_
  linarith only [hn.1, show b < √(T n) from hn.2]

theorem root_returns (hc : Clock T) (hl : HasLIL S T)
    (hs : Tendsto (fun n => |S (n + 1) - S n|) atTop (𝓝 0)) (a b : ℝ) (he : 0 < ε) :
    ∃ᶠ i in atTop, |S i - a * √(T i) - b| < ε := by
  refine local_returns (slow_steps hc (slow_root hc a) hs) ?_ (above_offset hl a b) he
  exact (above_offset hl.flip (-a) (-b)).mono fun _ hn => by linarith only [hn]

end Rati.Learning.Tube
