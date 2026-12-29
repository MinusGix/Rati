/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TwoStateLimit

/-! # Simulation of all future binary experiments

In a refining sequence, a later observation can always reproduce an
earlier one. The limiting binary risk profile determines which finite
experiments dominate every observation. It also decides whether a
sufficiently late source can approximate targets of every length.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Filter Rati.Math
open scoped Topology

variable {Θ : Type*} {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]

def Refining (K : ∀ n, Channel Θ (I n) ℝ) :=
  ∀ ⦃m n⦄, m ≤ n → (K n).BlackwellDominates (K m)

theorem refining_of_step {K : ∀ n, Channel Θ (I n) ℝ}
    (h : ∀ n, (K (n + 1)).BlackwellDominates (K n)) : Refining K := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact BlackwellDominates.refl _
  | succ n hn ih => exact (h n).trans ih

namespace TwoState

variable [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
  {K : ∀ n, Channel Bool (I n) ℝ} {L : ∀ n, Channel Bool (J n) ℝ}
  {f g : ℝ → ℝ} {t : ℝ}

theorem risk_antitone (h : Refining K) (ht : t ∈ Icc (0 : ℝ) 1) :
    Antitone (fun n => risk (K n) 1 t) :=
  fun _ _ hmn => dominates_iff_risk.mp (h hmn) t ht

theorem refining_limit (h : Refining K) :
    RiskLimit K atTop (fun t => ⨅ n, risk (K n) 1 t) :=
  fun t ht => tendsto_atTop_ciInf (risk_antitone h ht)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact ((risk_profile (K n) 1).bounds t ht).1⟩

theorem RiskLimit.le_stage (hf : RiskLimit K atTop f) (h : Refining K)
    (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) : f t ≤ risk (K n) 1 t :=
  le_of_tendsto (hf t ht) ((eventually_ge_atTop n).mono fun _ hn => risk_antitone h ht hn)

theorem RiskLimit.dominates_all_iff {Y : Type*} [Fintype Y] (hf : RiskLimit K atTop f)
    (h : Refining K) (A : Channel Bool Y ℝ) :
    (∀ n, A.BlackwellDominates (K n)) ↔ ∀ t ∈ Icc (0 : ℝ) 1, risk A 1 t ≤ f t := by
  refine ⟨fun ha t ht => ge_of_tendsto (hf t ht) (Eventually.of_forall fun n =>
    dominates_iff_risk.mp (ha n) t ht), fun ha n => dominates_iff_risk.mpr fun t ht => ?_⟩
  exact (ha t ht).trans (hf.le_stage h ht n)

omit [∀ n, Nonempty (I n)] in
/-- Uniform in the target horizon, even when it grows arbitrarily
quickly relative to the source horizon. The simulator can use both. -/
theorem RiskLimit.simulates_all_iff (hf : RiskLimit K atTop f) (hg : RiskLimit L atTop g)
    (h : Refining L) :
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ m, (K n).Simulates (L m) ε) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ g t := by
  constructor
  · intro ha
    apply (hf.deficiency_zero_iff hg).mp
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
      hb.trans_le deficiency_nonneg, fun b hb => ?_⟩
    filter_upwards [ha _ (half_pos hb)] with n hn
    exact (simulates_iff_deficiency.mp (hn n)).trans_lt (half_lt_self hb)
  intro he ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf.uniform ε hε] with n hn m
  refine simulates_iff_deficiency.mpr (deficiency_le _ _ hε.le fun t ht => ?_)
  rw [gap_eq_risk]
  have hc := hn t ht
  rw [Real.dist_eq, abs_lt] at hc
  linarith only [hc.1, he t ht, hg.le_stage h ht m]

theorem simulates_future (h : Refining K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m, (K n).Simulates (K m) ε :=
  ((refining_limit h).simulates_all_iff (refining_limit h) h).mpr (fun _ _ => le_rfl) ε hε

end TwoState
end Rati.Learning.Channel
