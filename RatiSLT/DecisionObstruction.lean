/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PolynomialTransfer
import RatiSLT.RegretExponent

/-! # An obstruction for every randomized rule

The laws and the sample spaces can change at every horizon.
Small enough errors at the pure population force vanishing
probability of the same event throughout the interior of
the corresponding information radius.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics Rati.Learning
open scoped Topology

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]
    {P : ∀ n, unitInterval → ProbDist (A n) ℝ}
    {B : ℕ → ℝ} {a d k L : ℝ} {v : ℕ → unitInterval}

theorem transfer_decay (h : ∀ n, Geometry (P n) (B n) k L) (hb : Tendsto B atTop atTop)
    (hk : 0 < k) (hl : 0 < L) (hv : ∀ᶠ n in atTop, (v n).val ≤ 1 / 2)
    (hd : Tendsto (fun n => divergence (P n) (v n) / log (B n)) atTop (𝓝 d))
    (ha : d < a) {g : ∀ n, A n → ℝ} (hg : ∀ n y, g n y ∈ Icc (0 : ℝ) 1)
    (he : PowerDecay B (fun n => (P n 0).expect (g n)) a) :
    Tendsto (fun n => (P n (v n)).expect (g n)) atTop (𝓝 0) := by
  obtain ⟨s, hs, hs'⟩ := exists_between ha
  obtain ⟨t, ht, ht'⟩ := exists_between hs'
  have hh := (he t ht').add ((tendsto_const_nhds (x := L / k * s / (t - s) ^ 2)).div_atTop
    (tendsto_log_atTop.comp hb))
  rw [zero_add] at hh
  refine squeeze_zero' (.of_forall fun n => Finset.sum_nonneg fun y _ =>
    mul_nonneg ((P n (v n)).nonneg y) (hg n y).1) ?_ hh
  filter_upwards [hb.eventually (eventually_gt_atTop 1), hv, hd.eventually (ge_mem_nhds hs)]
    with n hn hv' hd'
  exact (h n).power_transfer hn hk hl hv' ht hd' (hg n)

end Rati.SLT.Switch
