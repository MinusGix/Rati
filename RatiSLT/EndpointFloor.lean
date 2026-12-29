/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InflatedSwitch

/-! # A finite lower bound on errors at the endpoint

If predicting low is likely at a fraction just above
the switch, its probability at the pure population cannot
be too small. The multiplicative slack in the KL exponent
can be made arbitrarily small independently of the sample size.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L u a d M : ℝ} {x y : unitInterval}

theorem variance_allowance (hd : 0 ≤ d) (hm : 0 < M) (ha : 0 < a) :
    M * d / (a * d + M / a) ^ 2 ≤ 1 / 4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  have hh : a * d * (M / a) = M * d := by field_simp
  linarith only [hh, sq_nonneg (a * d - M / a)]

theorem Geometry.endpoint_floor (h : Geometry P B k L) (hb : 0 < B)
    (hk : 0 < k) (hl : 0 < L) (hu : u ∈ Ioc (0 : ℝ) (1 / 2))
    (hx : x.val ≤ 1 / 3) (hy : y.val = (1 + u) * x.val)
    (ha : 0 < a) (he : 3 * u * (L / k) ≤ a)
    {g : A → ℝ} (hg : ∀ z, g z ∈ Icc (0 : ℝ) 1) (hf : 3 / 4 ≤ (P y).expect g) :
    exp (-((1 + 2 * a) * divergence P x)) ≤
      2 * exp (4 * (L / k) / a) * (P 0).expect g := by
  let M := 4 * (L / k)
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨_, hc, hv⟩ := h.inflate hb hk hl hu hx hy
  have hd : 0 ≤ divergence P x :=
    le_trans (by positivity) (h.bounds (x := x) (by linarith)).1
  have hs : 0 < a * divergence P x + M / a := by positivity
  have ht : klDiv (P y) (P 0) + (a * divergence P x + M / a) ≤
      (1 + 2 * a) * divergence P x + M / a := by
    change divergence P y + _ ≤ _
    linarith only [hc, mul_le_mul_of_nonneg_right he hd]
  have hh := hf.trans (response_transfer (h.positive 0) (h.positive y) hg hs ht)
  have h₁ := (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans
    (variance_allowance hd hm ha)
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  rw [exp_add] at hh
  dsimp only [M, divergence] at hh h₁ ⊢
  linarith only [hh, h₁]

end Rati.SLT.Switch
