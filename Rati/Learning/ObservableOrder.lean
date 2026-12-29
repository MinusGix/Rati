/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Which orders of a shrinking response have infinite squared strength?

For a probe sequence tending to zero, two analytic responses are
square summably close exactly when all derivatives at orders of
infinite squared strength coincide. No rate, monotonicity or sign
condition is imposed on the probes.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.ProbeResponse
open Filter Set Asymptotics
open scoped Topology

variable {d u v : ℕ → ℝ} {f g : ℝ → ℝ} {k r : ℕ} {c : ℝ}

/-- The contribution of order k has infinite total squared strength. -/
def visible (d : ℕ → ℝ) (k : ℕ) := ¬ Summable fun n => (d n ^ k) ^ 2

def agrees (d : ℕ → ℝ) (f g : ℝ → ℝ) :=
  ∀ k, visible d k → iteratedDeriv k f 0 = iteratedDeriv k g 0

theorem visible_zero (d : ℕ → ℝ) : visible d 0 := by
  simp only [visible, pow_zero, one_pow]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

theorem visible.lower (h : visible d k) (hd : Tendsto d atTop (𝓝 0)) (hr : r ≤ k) :
    visible d r := by
  intro hs
  apply h
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [hd.abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))] with n hn
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [← sq_abs (d n ^ k), ← sq_abs (d n ^ r), abs_pow, abs_pow]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (abs_nonneg _) hn.le hr) 2

/-- A multiplicative factor tending to a nonzero constant is harmless.
This comparison also permits probes equal to zero infinitely often. -/
theorem factored_iff (h : Tendsto v atTop (𝓝 c)) (hc : c ≠ 0)
    (he : ∀ᶠ n in atTop, u n = d n ^ k * v n) :
    Summable (fun n => u n ^ 2) ↔ ¬ visible d k := by
  have hv : v =Θ[atTop] fun _ => (1 : ℝ) :=
    (continuousAt_id.isTheta hc).comp_tendsto h
  have he' : u =ᶠ[atTop] fun n => d n ^ k * v n := he
  have hu : u =Θ[atTop] fun n => d n ^ k := he'.isTheta.trans (by
    simpa using (isTheta_refl (fun n => d n ^ k) atTop).mul hv)
  rw [visible, not_not]
  exact (hu.pow 2).summable_iff_nat

theorem order_iff (hd : Tendsto d atTop (𝓝 0)) (hf : AnalyticAt ℝ f 0)
    (ho : analyticOrderAt f 0 = k) :
    Summable (fun n => f (d n) ^ 2) ↔ ¬ visible d k := by
  obtain ⟨g, hg, hg₀, he⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  refine factored_iff (hg.continuousAt.tendsto.comp hd) hg₀ ?_
  filter_upwards [hd.eventually he] with n hn
  simpa only [sub_zero, smul_eq_mul, Function.comp_apply] using hn

theorem summable_iff (hd : Tendsto d atTop (𝓝 0)) (hf : AnalyticAt ℝ f 0) :
    Summable (fun n => f (d n) ^ 2) ↔
      ∀ k, visible d k → iteratedDeriv k f 0 = 0 := by
  by_cases ho : analyticOrderAt f 0 = ⊤
  · constructor
    · intro _ k _
      apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := k + 1) hf).mp
        (by rw [ho]; exact le_top) k (Nat.lt_succ_self k)
    intro _
    refine (summable_zero (β := ℕ) (α := ℝ)).congr_atTop ?_
    filter_upwards [hd.eventually (analyticOrderAt_eq_top.mp ho)] with n hn
    simp [hn]
  have he := (Nat.cast_analyticOrderNatAt ho).symm
  have hh := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp he
  rw [order_iff hd hf he]
  refine ⟨fun h k hk => hh.1 k (lt_of_not_ge fun hle => h (hk.lower hd hle)), ?_⟩
  exact fun h hv => hh.2 (h _ hv)

theorem difference_iff (hd : Tendsto d atTop (𝓝 0)) (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) :
    Summable (fun n => (g (d n) - f (d n)) ^ 2) ↔ agrees d f g := by
  change Summable (fun n => (g - f) (d n) ^ 2) ↔ _
  rw [summable_iff hd (hg.sub hf)]
  exact forall_congr' fun k => forall_congr' fun _ => by
    rw [iteratedDeriv_sub hg.contDiffAt hf.contDiffAt, sub_eq_zero, eq_comm]

end Rati.Learning.ProbeResponse
