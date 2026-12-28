/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Maximal
import RatiSLTExamples.HistoryStrong
import RatiSLTExamples.RetainedHistory

/-!
# One maximal bound for every retained power schedule

At zero reward all scores come from the same fair signs. Summation by
parts compares them to a single maximum at the fastest allowed decay. This
keeps the estimates uniform even for continuous mixtures of speeds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Finset Set Filter MeasureTheory Rati.Learning ProbDist.PartialSums
open scoped Topology

def incrementAt (b : ℝ) (a : ℕ → Bool) (i : ℕ) := decay b (i + 1) * sign (a i)

def maxScore (b : ℝ) (a : ℕ → Bool) (n : ℕ) := peak (incrementAt b a) n

def increment := incrementAt (1 / 2)

def fluctuation (a : ℕ → Bool) (n : ℕ) := peak (increment a) n

variable {n : ℕ} {α : ℝ}

theorem decay_factor (α b : ℝ) (i : ℕ) :
    decay α (i+1) = (↑(i+1) : ℝ) ^ (b-α) * decay b (i+1) := by
  unfold decay
  rw [← Real.rpow_add (by positivity : 0 < (↑(i+1) : ℝ))]
  ring_nf

theorem factor_decay (α : ℝ) (i : ℕ) :
    decay α (i+1) = (↑(i+1) : ℝ) ^ (1/2 - α) * decay (1/2) (i+1) :=
  decay_factor α (1/2) i

theorem score_upper_at {b : ℝ} (hn : 1 ≤ n) (ha : α ≤ b) (a : ℕ → Bool) :
    |score (cumulative (decay α) n) 0 (fun i => a i)| ≤
      2 * (n : ℝ) ^ (b - α) * maxScore b a n := by
  let f (i : ℕ) := (↑(i + 1) : ℝ) ^ (b - α)
  have hf : Monotone f := fun i j hij =>
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hij) (sub_nonneg.mpr ha)
  have he := reweight (incrementAt b a) f hf (by unfold f; positivity) n
  unfold f at he
  rw [Nat.sub_add_cancel hn] at he
  refine le_trans (le_of_eq (congrArg abs ?_)) he
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [scoreTerm, cumulative, decay_factor α b, incrementAt, mul_assoc]

theorem score_upper (hn : 1 ≤ n) (ha : α ≤ 1 / 2) (a : ℕ → Bool) :
    |score (cumulative (decay α) n) 0 (fun i => a i)| ≤
      2 * (n : ℝ) ^ (1/2 - α) * fluctuation a n :=
  score_upper_at hn ha a

def tailWeights (α : ℝ) (n : ℕ) (i : Fin n) :=
  if i.val < n.sqrt then 0 else cumulative (decay α) n i

theorem tail_lower (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (ha : α ≤ 1 / 2) :
    (n : ℝ) ^ (1/2 - α) * (logSize n / 4) ≤ strength (tailWeights α n) := by
  have hp : 0 ≤ 1/2 - α := sub_nonneg.mpr ha
  refine (mul_le_mul_of_nonneg_left (late_lower hn hl) (by positivity :
    0 ≤ (n : ℝ) ^ (1/2 - α))).trans ?_
  rw [strength, strength, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [late, tailWeights]
  split_ifs with h
  · simp
  have hi : n ≤ (i.val + 1) ^ 2 :=
    (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left (by omega) _)
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ))
    (show (n : ℝ) ≤ (↑(i.val + 1) : ℝ) ^ 2 by exact_mod_cast hi) hp
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm (↑(2 : ℕ) : ℝ),
    Real.rpow_mul_natCast (by positivity)] at he
  unfold exposure cumulative
  rw [factor_decay α, mul_pow]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem strength_lower (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (ha : α ≤ 1 / 2) :
    (n : ℝ) ^ (1/2 - α) * (logSize n / 4) ≤ strength (cumulative (decay α) n) := by
  refine (tail_lower hn hl ha).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [tailWeights]
  split <;> simp [sq_nonneg]

def extend (a : Fin n → Bool) (i : ℕ) := if h : i < n then a ⟨i, h⟩ else false

@[simp] theorem extend_fin (a : Fin n → Bool) (i : Fin n) : extend a i = a i := by
  simp [extend, i.isLt]

def fair (n : ℕ) := ProbDist.pi (Y := fun _ : Fin n => Bool) (fun _ => choice 0)

theorem maxScore_sq (β : ℝ) (n : ℕ) :
    (fair n).expect (fun a => maxScore β (extend a) n ^ 2) ≤
      4 * strength (cumulative (decay β) n) := by
  let f (i : Fin n) (b : Bool) := cumulative (decay β) n i * sign b
  have h (i : Fin n) : (choice 0).expect (f i) = 0 := by
    unfold f
    rw [ProbDist.expect_const_mul, expect_sign, Real.tanh_zero, mul_zero]
  have he (i : Fin n) : (choice 0).expect (fun b => f i b ^ 2) = cumulative (decay β) n i ^ 2 := by
    simp only [f, mul_pow, sign_sq, mul_one, ProbDist.expect_const]
  have hz (x : Fin n → Bool) (i : Fin n) : incrementAt β (extend x) i = f i (x i) := by
    simp only [incrementAt, extend_fin]
    rfl
  refine (expect_peak_sq (Y := fun _ : Fin n => Bool) (fun _ => choice 0) f h
    (fun a => incrementAt β (extend a)) hz).trans_eq ?_
  simp_rw [he]
  rfl

theorem fluctuation_sq (n : ℕ) :
    (fair n).expect (fun a => fluctuation (extend a) n ^ 2) ≤ 4 * (harmonic n : ℝ) := by
  rw [← strength_critical_cumulative]
  exact maxScore_sq (1 / 2) n

theorem fluctuation_limit {a : ℕ → Bool}
    (h : Tendsto (fun n => value (increment a) n / (harmonic n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => fluctuation a n / logSize n) atTop (𝓝 0) := by
  have he : Tendsto (fun k => |value (increment a) k / logSize k|) atTop (𝓝 0) := by
    have hv := ((prefix_negligible h tendsto_id (fun _ => le_rfl)).mul_const
      (curvature / 6)).abs
    rw [zero_mul, abs_zero] at hv
    refine hv.congr' ?_
    filter_upwards [logSize_atTop.eventually (eventually_gt_atTop 0)] with k hk
    have hc := curvature_pos
    change |value (increment a) k / slope k * _| = _
    rw [slope]
    field_simp
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [logSize_atTop.eventually (eventually_gt_atTop 0)] with n hn
    exact hc.trans_le (div_nonneg (peak_nonneg _ _) hn.le)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((he.eventually (gt_mem_nhds hc)).and (logSize_atTop.eventually (eventually_gt_atTop 0)))
  have ht := (tendsto_const_nhds (x := fluctuation a N)).div_atTop logSize_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hc),
    logSize_atTop.eventually (eventually_gt_atTop 0)] with n hb hn
  obtain ⟨k, hk, heq⟩ := peak_eq_value (increment a) n
  rw [fluctuation, heq]
  rcases le_total k N with h₁ | h₁
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      ((value_le _ _).trans (peak_mono _ h₁)) hn.le) hb
  obtain ⟨hd, hp⟩ := hN k h₁
  rw [abs_div, abs_of_pos hp] at hd
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (abs_nonneg _) hp (logSize_mono hk)) hd

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool}

theorem ae_fluctuation (hiid : SingularLearningTheory.IsIIDSample
    (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => fluctuation (fun i => X i ω) n / logSize n) atTop (𝓝 0) := by
  have ht := (fair_history hiid _).ae_score_div_strength
    ((cumulative_decay_diverges_iff (1/2)).mpr le_rfl)
  simp_rw [strength_critical_cumulative, cumulativeScore_eq, scoreTerm, mul_zero,
    Real.tanh_zero, sub_zero] at ht
  exact ht.mono fun _ h => fluctuation_limit h

end Rati.SLT.DiscountProbe.Ages
