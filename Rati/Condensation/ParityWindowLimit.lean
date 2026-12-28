/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWindowOptimal

/-!
# Entropy price at vanishing shortfall

At dyadic precision the last atom is a full half. The finite optimum
is a geometric sum with the remaining mass moved to the idle atom.
As precision increases it tends to the cost of the infinite sequence.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open EventGrid Filter Topology

variable {t b : ℝ} {k : ℕ}

theorem cut_dyadic (ht : 0 < t) (k : ℕ) : Cut t (t / 2 ^ (k + 1)) k := by
  refine ⟨?_,le_rfl⟩
  rw [pow_succ,← div_div]
  exact half_lt_self (by positivity)

/-- At this precision the only truncation is at the end. -/
theorem dyadic_price (t : ℝ) (k : ℕ) :
    windowPrice t (t / 2 ^ (k + 1)) k =
      negMulLog (1 - (t - t / 2 ^ (k + 1))) + geometric t - geometric (t / 2 ^ (k + 1)) := by
  rw [windowPrice,ending,pow_succ,← div_div,sub_half]
  linarith only [geometric_step (t / 2^k)]

theorem price_limit (t : ℝ) :
    Tendsto (fun k : ℕ => windowPrice t (t / 2 ^ (k + 1)) k) atTop (𝓝 (reserveCost t)) := by
  let f (δ : ℝ) := negMulLog (1 - (t - δ)) + geometric t - geometric δ
  have a : Continuous f := by unfold f geometric; fun_prop
  have e : reserveCost t = f 0 := by
    simp only [f,reserveCost,geometric,sub_zero,negMulLog_zero,zero_mul,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  simp_rw [dyadic_price,e]
  exact (a.tendsto 0).comp ((halving_limit t).comp (tendsto_add_atTop_nat 1))

/-- To beat a proposed entropy budget below the limiting price it
suffices to request a single positive coverage precision. -/
theorem window_floor (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) (h : b < reserveCost t) :
    ∃ δ > (0:ℝ), ∀ {U : Type} [Fintype U] (μ : Law U), Window μ t δ → b < μ.H id := by
  obtain ⟨k,p⟩ := ((price_limit t).eventually_const_lt h).exists
  have tp := ht.1
  exact ⟨t / 2 ^ (k+1),by positivity,fun μ w =>
    p.trans_le (w.entropy (Ioc_subset_Icc_self ht) (cut_dyadic tp k))⟩

end Rati.Condensation.NoisyParity.Masks.Stability
