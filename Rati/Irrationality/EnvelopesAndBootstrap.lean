/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.BestOfN
import Rati.Irrationality.Corrigibility

/-!
# Coherent Bellman Envelopes and the Safe Bootstrap Window Theorem

Bridges two central threads of the formalization:

1. **§1 Coherent Envelopes Bridging the Non-Monotone Bellman Chasm**:
   Chan, Critch, & Dragan's sophisticated Boltzmann backup (`boltzBackup`) and exponential
   optimism warp (`optimismWarp`) are neither monotone nor contractive (`boltzBackup_not_monotone`,
   `optimism_not_monotone`). Nevertheless, their value-iteration trajectories are tightly
   sandwiched at *every* finite horizon `h` (and at any fixed point) by monotone, contractive
   coherent envelopes:
   * Pointwise sandwich inequalities:
     - `finMin_le_boltzBackup`, `boltzBackup_le_finMax`, `finMax_le_softMaxBackup`,
       `softMaxBackup_le_finMax_add`, `boltzBackup_le_softMaxBackup`.
     - `finMin_le_optimism`, `optimism_le_finMax`, Chebyshev covariance inequality
       `expect_le_optimism` (for `ω ≥ 0`), `optimism_le_expect` (for `ω ≤ 0`).
     - `finMin_le_entropicChanceEval`, `entropicChanceEval_le_finMax`, plus the full entropic
       chain `expect_le_entropicChanceEval` and `entropicChanceEval_le_optimism` (for `ω > 0`).
   * General `ℝ`-free **`nonmonotone_valueIter_sandwich`** theorem (requiring monotonicity only of
     the outer envelopes `spec_lo` and `spec_hi`, NOT of `spec`), plus its asymptotic fixed-point
     corollary **`nonmonotone_fixedPt_sandwich`**.
   * Concrete contractive envelopes `pessimisticSpec` and `optimisticMaxSpec` (`IsMonotone` and
     `IsLipschitz γ`), yielding **`boltz_valueIter_sandwich`**,
     **`boltz_valueIter_sandwich_softMax`**, **`optimism_valueIter_sandwich`**, and
     **`optimism_valueIter_sandwich_entropic`**.

2. **§2 The "Safe Bootstrap Window" Theorem (Minimal Strong-Yet-Aligned System)**:
   Combines Best-of-`N` base-prior amplification (`BestOfN.lean`) with the Boltzmann-oversight
   off-switch phase transition (`Corrigibility.lean`) into a 3-constraint system
   (`IsCapable`, `IsGoodhartSafe`, `IsCorrigible`, `InSafeBootstrapWindow`):
   * **`safeBootstrap_guarantees_actual_bounds`**: instantiates the 3 constraints directly onto
     Best-of-`N` good-set reliability, proxy-independent Goodhart event safety, KL budget, and
     strict corrigibility in the symmetric off-switch game.
   * **`higher_base_prior_expands_safe_window`**: proves monotone window expansion in base quality
     `pG`, automatic safety & KL tightening for smaller budgets, and explicit budget reduction under
     failure-rate power amplification.
   * **`tabula_rasa_empty_vs_llm_safe_bootstrap`**: proves a sharp concrete separation at
     `δ_cap = 1/10`, `δ_safe = 1/10`, `pBad = 1/100`, `(p_unc = 3/4, g = 1, β_H = 2)` — a weak
     tabula-rasa base (`pG = 1/1000`) has an **empty** safe bootstrap window, whereas a strong
     pretrained base (`pG = 1/2`) satisfies all three constraints at `n = 3` (`N = 4`).
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1.1 Pointwise Envelope / Sandwich Bounds (`R := ℝ`) -/

section PointwiseEnvelopes

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Every Boltzmann backup lies above the action minimum. -/
theorem finMin_le_boltzBackup [Nonempty A] (β : ℝ) (q : A → ℝ) :
    finMin q ≤ boltzBackup β q :=
  (boltzPolicy β q).finMin_le_expect q

/-- Every Boltzmann backup lies below the action maximum. -/
theorem boltzBackup_le_finMax [Nonempty A] (β : ℝ) (q : A → ℝ) :
    boltzBackup β q ≤ finMax q :=
  (boltzPolicy β q).expect_le_finMax q

/-- For `β > 0`, the SoftMax / LogSumExp backup upper-bounds the hard action maximum `finMax q`. -/
theorem finMax_le_softMaxBackup [Nonempty A] {β : ℝ} (hβ : 0 < β) (q : A → ℝ) :
    finMax q ≤ softMaxBackup β q := by
  rcases finMax_exists q with ⟨a₀, ha₀⟩
  have hexp_le : Real.exp (β * finMax q) ≤ ∑ a : A, Real.exp (β * q a) := by
    rw [ha₀]
    exact Finset.single_le_sum (fun a _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ a₀)
  have hlog : β * finMax q ≤ Real.log (∑ a : A, Real.exp (β * q a)) := by
    calc β * finMax q
        = Real.log (Real.exp (β * finMax q)) := (Real.log_exp _).symm
      _ ≤ Real.log (∑ a : A, Real.exp (β * q a)) :=
          Real.log_le_log (Real.exp_pos _) hexp_le
  unfold softMaxBackup
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / β by positivity)
  have hEq : 1 / β * (β * finMax q) = finMax q := by field_simp [ne_of_gt hβ]
  linarith

/-- For `β > 0`, the SoftMax / LogSumExp backup exceeds `finMax q` by at most `log |A| / β`. -/
theorem softMaxBackup_le_finMax_add [Nonempty A] {β : ℝ} (hβ : 0 < β) (q : A → ℝ) :
    softMaxBackup β q ≤ finMax q + Real.log (Fintype.card A : ℝ) / β := by
  have hsum_pos : 0 < ∑ a : A, Real.exp (β * q a) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le :
      ∑ a : A, Real.exp (β * q a) ≤ (Fintype.card A : ℝ) * Real.exp (β * finMax q) := by
    calc ∑ a : A, Real.exp (β * q a)
        ≤ ∑ _a : A, Real.exp (β * finMax q) :=
          Finset.sum_le_sum fun a _ =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_finMax q a) (le_of_lt hβ))
      _ = (Fintype.card A : ℝ) * Real.exp (β * finMax q) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlog :
      Real.log (∑ a : A, Real.exp (β * q a)) ≤
        Real.log (Fintype.card A : ℝ) + β * finMax q := by
    calc Real.log (∑ a : A, Real.exp (β * q a))
        ≤ Real.log ((Fintype.card A : ℝ) * Real.exp (β * finMax q)) :=
          Real.log_le_log hsum_pos hsum_le
      _ = Real.log (Fintype.card A : ℝ) + Real.log (Real.exp (β * finMax q)) :=
          Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt (Real.exp_pos _))
      _ = Real.log (Fintype.card A : ℝ) + β * finMax q := by rw [Real.log_exp]
  unfold softMaxBackup
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / β by positivity)
  have hEq :
      1 / β * (Real.log (Fintype.card A : ℝ) + β * finMax q) =
        finMax q + Real.log (Fintype.card A : ℝ) / β := by
    field_simp [ne_of_gt hβ]
    ring
  linarith

/-- For `β > 0`, Chan et al.'s `boltzBackup` is bounded above by the coherent `softMaxBackup`. -/
theorem boltzBackup_le_softMaxBackup [Nonempty A] {β : ℝ} (hβ : 0 < β) (q : A → ℝ) :
    boltzBackup β q ≤ softMaxBackup β q :=
  le_trans (boltzBackup_le_finMax β q) (finMax_le_softMaxBackup hβ q)

/-- Every optimism-warped expectation lies above `finMin u`. -/
theorem finMin_le_optimism [Nonempty S] (ω : ℝ) (d : ProbDist S ℝ) (u : S → ℝ) :
    finMin u ≤ (optimismWarp ω d u).expect u :=
  (optimismWarp ω d u).finMin_le_expect u

/-- Every optimism-warped expectation lies below `finMax u`. -/
theorem optimism_le_finMax [Nonempty S] (ω : ℝ) (d : ProbDist S ℝ) (u : S → ℝ) :
    (optimismWarp ω d u).expect u ≤ finMax u :=
  (optimismWarp ω d u).expect_le_finMax u

private lemma optimism_partition_pos (ω : ℝ) (d : ProbDist S ℝ) (u : S → ℝ) :
    0 < ∑ s : S, d s * Real.exp (ω * u s) := by
  rcases exists_prob_pos d with ⟨s₀, hs₀⟩
  exact lt_of_lt_of_le (mul_pos hs₀ (Real.exp_pos _))
    (Finset.single_le_sum
      (fun s _ => mul_nonneg (d.nonneg s) (le_of_lt (Real.exp_pos _)))
      (Finset.mem_univ s₀))

/-- **Chebyshev Covariance Inequality for Optimism (`ω ≥ 0`)**:
Tilting `d` by the monotone weight `s ↦ exp(ω * u s)` weakly increases expected payoff:
`d.expect u ≤ (optimismWarp ω d u).expect u`. -/
theorem expect_le_optimism {ω : ℝ} (hω : 0 ≤ ω) (d : ProbDist S ℝ) (u : S → ℝ) :
    d.expect u ≤ (optimismWarp ω d u).expect u := by
  set Z := ∑ s : S, d s * Real.exp (ω * u s)
  have hZ_pos : 0 < Z := optimism_partition_pos ω d u
  have hopt :
      (optimismWarp ω d u).expect u = (∑ s : S, d s * Real.exp (ω * u s) * u s) / Z := by
    unfold ProbDist.expect
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [optimismWarp_apply, Z, div_mul_eq_mul_div]
  rw [hopt, le_div_iff₀ hZ_pos]
  have hpair_nonneg :
      ∀ s s' : S,
        0 ≤ d s * d s' * (Real.exp (ω * u s) - Real.exp (ω * u s')) * (u s - u s') := by
    intro s s'
    have hd : 0 ≤ d s * d s' := mul_nonneg (d.nonneg s) (d.nonneg s')
    have hcov : 0 ≤ (Real.exp (ω * u s) - Real.exp (ω * u s')) * (u s - u s') := by
      rcases le_total (u s') (u s) with hle | hle
      · exact mul_nonneg
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hω)))
          (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hω)))
          (sub_nonpos.mpr hle)
    rw [mul_assoc]
    exact mul_nonneg hd hcov
  have hD_nonneg :
      0 ≤ ∑ s : S, ∑ s' : S,
        d s * d s' * (Real.exp (ω * u s) - Real.exp (ω * u s')) * (u s - u s') :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ => hpair_nonneg s s'
  have hD_eq :
      (∑ s : S, ∑ s' : S,
        d s * d s' * (Real.exp (ω * u s) - Real.exp (ω * u s')) * (u s - u s')) =
      2 * ((∑ s : S, d s * Real.exp (ω * u s) * u s) - d.expect u * Z) := by
    have hsplit :
        ∀ s s' : S,
          d s * d s' * (Real.exp (ω * u s) - Real.exp (ω * u s')) * (u s - u s') =
          (d s * Real.exp (ω * u s) * u s) * d s' +
            d s * (d s' * Real.exp (ω * u s') * u s') -
            (d s * Real.exp (ω * u s)) * (d s' * u s') -
            (d s * u s) * (d s' * Real.exp (ω * u s')) := fun s s' => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    change (∑ s : S, d s * Real.exp (ω * u s) * u s) * (∑ s' : S, d s') +
        (∑ s : S, d s) * (∑ s' : S, d s' * Real.exp (ω * u s') * u s') -
        Z * d.expect u - d.expect u * Z =
      2 * ((∑ s : S, d s * Real.exp (ω * u s) * u s) - d.expect u * Z)
    rw [d.sum_eq_one]
    ring
  linarith

/-- Pessimism counterpart (`ω ≤ 0`): tilting by `exp(ω * u)` weakly lowers expected payoff. -/
theorem optimism_le_expect {ω : ℝ} (hω : ω ≤ 0) (d : ProbDist S ℝ) (u : S → ℝ) :
    (optimismWarp ω d u).expect u ≤ d.expect u := by
  have h := expect_le_optimism (neg_nonneg.mpr hω) d (fun s => -u s)
  have hwarp : optimismWarp (-ω) d (fun s => -u s) = optimismWarp ω d u := by
    ext s
    simp [optimismWarp_apply]
  rw [hwarp] at h
  have hneg1 : d.expect (fun s => -u s) = -d.expect u := by
    unfold ProbDist.expect; simp [mul_neg]
  have hneg2 : (optimismWarp ω d u).expect (fun s => -u s) = -(optimismWarp ω d u).expect u := by
    unfold ProbDist.expect; simp [mul_neg]
  linarith

/-- Entropic risk chance evaluation is exact on constant payoff functions for every `ω : ℝ`. -/
lemma entropicChanceEval_const (ω : ℝ) (d : ProbDist S ℝ) (c : ℝ) :
    entropicChanceEval ω d (fun _ => c) = c := by
  unfold entropicChanceEval
  split_ifs with hω
  · exact d.expect_const c
  · rw [d.expect_const, Real.log_exp]
    field_simp [hω]

/-- Entropic risk chance evaluation lies above `finMin u` for every `ω : ℝ` (in particular
`ω > 0`). -/
theorem finMin_le_entropicChanceEval [Nonempty S] (ω : ℝ) (d : ProbDist S ℝ) (u : S → ℝ) :
    finMin u ≤ entropicChanceEval ω d u := by
  calc finMin u
      = entropicChanceEval ω d (fun _ => finMin u) := (entropicChanceEval_const ω d _).symm
    _ ≤ entropicChanceEval ω d u := entropicChanceEval_mono ω d _ _ (finMin_le u)

/-- Entropic risk chance evaluation lies below `finMax u` for every `ω : ℝ` (in particular
`ω > 0`). -/
theorem entropicChanceEval_le_finMax [Nonempty S] (ω : ℝ) (d : ProbDist S ℝ) (u : S → ℝ) :
    entropicChanceEval ω d u ≤ finMax u := by
  calc entropicChanceEval ω d u
      ≤ entropicChanceEval ω d (fun _ => finMax u) := entropicChanceEval_mono ω d _ _ (le_finMax u)
    _ = finMax u := entropicChanceEval_const ω d _

/-- Jensen lower bound for risk-seeking entropic evaluation (`ω > 0`):
`d.expect u ≤ entropicChanceEval ω d u`. -/
theorem expect_le_entropicChanceEval {ω : ℝ} (hω : 0 < ω) (d : ProbDist S ℝ) (u : S → ℝ) :
    d.expect u ≤ entropicChanceEval ω d u := by
  set Z := d.expect (fun s => Real.exp (ω * u s))
  have hZ_pos : 0 < Z := optimism_partition_pos ω d u
  have hpt : ∀ s : S,
      d s * (1 + ω * (u s - d.expect u)) ≤
        d s * (Real.exp (ω * u s) / Real.exp (ω * d.expect u)) := fun s => by
    refine mul_le_mul_of_nonneg_left ?_ (d.nonneg s)
    have h := Real.add_one_le_exp (ω * (u s - d.expect u))
    have hmul : ω * (u s - d.expect u) = ω * u s - ω * d.expect u := by ring
    rw [hmul, Real.exp_sub] at h
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ => hpt s
  have hLHS : ∑ s : S, d s * (1 + ω * (u s - d.expect u)) = 1 := by
    have hexp :
        ∑ s : S, d s * (1 + ω * (u s - d.expect u)) =
          (∑ s : S, d s) + ω * ((∑ s : S, d s * u s) - (∑ s : S, d s) * d.expect u) := by
      rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hexp, d.sum_eq_one]
    change 1 + ω * (d.expect u - 1 * d.expect u) = 1
    ring
  have hRHS :
      ∑ s : S, d s * (Real.exp (ω * u s) / Real.exp (ω * d.expect u)) =
        Z / Real.exp (ω * d.expect u) := by
    unfold Z ProbDist.expect
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hLHS, hRHS, le_div_iff₀ (Real.exp_pos _), one_mul] at hsum
  have hlog : ω * d.expect u ≤ Real.log Z := by
    calc ω * d.expect u
        = Real.log (Real.exp (ω * d.expect u)) := (Real.log_exp _).symm
      _ ≤ Real.log Z := Real.log_le_log (Real.exp_pos _) hsum
  unfold entropicChanceEval
  rw [ite_eq_right (ne_of_gt hω)]
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / ω by positivity)
  have hEq : 1 / ω * (ω * d.expect u) = d.expect u := by field_simp [ne_of_gt hω]
  linarith

/-- Gibbs / variational bound (`ω > 0`): coherent entropic risk is bounded above by Chan et al.'s
exponential optimism expectation `entropicChanceEval ω d u ≤ (optimismWarp ω d u).expect u`. -/
theorem entropicChanceEval_le_optimism {ω : ℝ} (hω : 0 < ω) (d : ProbDist S ℝ) (u : S → ℝ) :
    entropicChanceEval ω d u ≤ (optimismWarp ω d u).expect u := by
  set p := optimismWarp ω d u
  set Z := ∑ s : S, d s * Real.exp (ω * u s)
  have hZ_pos : 0 < Z := optimism_partition_pos ω d u
  have hpt : ∀ s : S, p s * (1 + (Real.log Z - ω * u s)) ≤ d s := fun s => by
    have h := Real.add_one_le_exp (Real.log Z - ω * u s)
    have hmul : p s * (1 + (Real.log Z - ω * u s)) ≤ p s * Real.exp (Real.log Z - ω * u s) :=
      mul_le_mul_of_nonneg_left (by linarith) (p.nonneg s)
    have hcancel : p s * Real.exp (Real.log Z - ω * u s) = d s := by
      rw [Real.exp_sub, Real.exp_log hZ_pos]
      change (d s * Real.exp (ω * u s) / Z) * (Z / Real.exp (ω * u s)) = d s
      have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
      have he_ne : Real.exp (ω * u s) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [hZ_ne, he_ne]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ => hpt s
  have hLHS :
      ∑ s : S, p s * (1 + (Real.log Z - ω * u s)) =
        1 + Real.log Z - ω * p.expect u := by
    have hexp :
        ∑ s : S, p s * (1 + (Real.log Z - ω * u s)) =
          (∑ s : S, p s) + (∑ s : S, p s) * Real.log Z - ω * (∑ s : S, p s * u s) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hexp, p.sum_eq_one]
    change 1 + 1 * Real.log Z - ω * p.expect u = 1 + Real.log Z - ω * p.expect u
    ring
  rw [hLHS, d.sum_eq_one] at hsum
  have hlog_le : Real.log Z ≤ ω * p.expect u := by linarith
  unfold entropicChanceEval
  rw [ite_eq_right (ne_of_gt hω)]
  have hmul := mul_le_mul_of_nonneg_left hlog_le (show (0 : ℝ) ≤ 1 / ω by positivity)
  have hEq : 1 / ω * (ω * p.expect u) = p.expect u := by field_simp [ne_of_gt hω]
  change 1 / ω * Real.log Z ≤ p.expect u
  linarith

end PointwiseEnvelopes

/-! ### §1.2 General `ℝ`-Free Non-Monotone Value-Iteration Sandwich Theorem -/

section NonMonotoneSandwich

variable {S A R : Type*} [Fintype S] [Fintype A] [Field R] [LinearOrder R]

/-- **General Non-Monotone Value-Iteration Sandwich Theorem (`ℝ`-free)**:
If a (possibly non-monotone, non-contractive!) Bellman specification `spec` is pointwise
sandwiched between two monotone specifications `spec_lo` and `spec_hi`, then for *every* horizon
`h : ℕ` and *every* state `s : S`, `spec.valueIter M V₀ h s` stays sandwiched between
`spec_lo.valueIter M V₀ h s` and `spec_hi.valueIter M V₀ h s`. -/
theorem nonmonotone_valueIter_sandwich
    {spec_lo spec spec_hi : BellmanSpec S A R}
    (hlo_mono : spec_lo.IsMonotone) (hhi_mono : spec_hi.IsMonotone)
    (M : MDP S A R)
    (hlo : ∀ V s, spec_lo.bellmanOp M V s ≤ spec.bellmanOp M V s)
    (hhi : ∀ V s, spec.bellmanOp M V s ≤ spec_hi.bellmanOp M V s)
    (V₀ : S → R) :
    ∀ (h : ℕ) (s : S),
      spec_lo.valueIter M V₀ h s ≤ spec.valueIter M V₀ h s ∧
      spec.valueIter M V₀ h s ≤ spec_hi.valueIter M V₀ h s
  | 0, _ => ⟨le_rfl, le_rfl⟩
  | h + 1, s => by
      have ih := nonmonotone_valueIter_sandwich hlo_mono hhi_mono M hlo hhi V₀ h
      simp only [BellmanSpec.valueIter, Function.iterate_succ_apply']
      constructor
      · exact le_trans
          (BellmanSpec.bellmanOp_mono hlo_mono M (fun s' => (ih s').1) s)
          (hlo (spec.valueIter M V₀ h) s)
      · exact le_trans
          (hhi (spec.valueIter M V₀ h) s)
          (BellmanSpec.bellmanOp_mono hhi_mono M (fun s' => (ih s').2) s)

end NonMonotoneSandwich

section NonMonotoneFixedPtSandwich

variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

/-- **Asymptotic Fixed-Point Envelope (`R := ℝ`)**:
Any fixed point `V` of a (possibly non-monotone) `spec.bellmanOp M` is pointwise sandwiched
between the unique Banach fixed points of any monotone contractive outer envelopes `spec_lo` and
`spec_hi`. -/
theorem nonmonotone_fixedPt_sandwich
    {L_lo L_hi : ℝ} {spec_lo spec spec_hi : BellmanSpec S A ℝ}
    (hlo_mono : spec_lo.IsMonotone) (hhi_mono : spec_hi.IsMonotone)
    (hlo_lip : spec_lo.IsLipschitz L_lo) (hL_lo : L_lo < 1)
    (hhi_lip : spec_hi.IsLipschitz L_hi) (hL_hi : L_hi < 1)
    (M : MDP S A ℝ)
    (hlo : ∀ V s, spec_lo.bellmanOp M V s ≤ spec.bellmanOp M V s)
    (hhi : ∀ V s, spec.bellmanOp M V s ≤ spec_hi.bellmanOp M V s)
    {V : S → ℝ} (hfix : spec.bellmanOp M V = V) (s : S) :
    spec_lo.fixedPointVal hlo_lip hL_lo M s ≤ V s ∧
    V s ≤ spec_hi.fixedPointVal hhi_lip hL_hi M s := by
  have hiter : ∀ h : ℕ, spec.valueIter M V h = V := fun h =>
    Function.IsFixedPt.iterate hfix h
  have hsnd := nonmonotone_valueIter_sandwich hlo_mono hhi_mono M hlo hhi V
  have htend_lo :
      Filter.Tendsto (fun h => spec_lo.valueIter M V h s) Filter.atTop
        (nhds (spec_lo.fixedPointVal hlo_lip hL_lo M s)) :=
    ((continuous_apply s).tendsto _).comp
      (spec_lo.valueIter_tendsto_fixedPointVal hlo_lip hL_lo M V)
  have htend_hi :
      Filter.Tendsto (fun h => spec_hi.valueIter M V h s) Filter.atTop
        (nhds (spec_hi.fixedPointVal hhi_lip hL_hi M s)) :=
    ((continuous_apply s).tendsto _).comp
      (spec_hi.valueIter_tendsto_fixedPointVal hhi_lip hL_hi M V)
  refine ⟨le_of_tendsto htend_lo (Filter.Eventually.of_forall fun h => ?_),
    ge_of_tendsto htend_hi (Filter.Eventually.of_forall fun h => ?_)⟩
  · simpa [hiter h] using (hsnd h s).1
  · simpa [hiter h] using (hsnd h s).2

end NonMonotoneFixedPtSandwich

/-! ### §1.3 Concrete Envelopes for Non-Contractive `withBoltzmann` and `withOptimism` -/

section ConcreteEnvelopes

variable {S A R : Type*} [Fintype S] [Fintype A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `ℝ`-free 1-Lipschitz (non-expansive) bound for `finMin` in the supremum norm. -/
lemma finMin_nonExpansive [Nonempty A] :
    BellmanSpec.AggNonExpansive (finMin (α := A) (R := R)) := by
  intro q₁ q₂
  have hsub : ∀ f g : A → R, finMin f - finMin g ≤ finMax (fun a => |f a - g a|) := by
    intro f g
    rcases finMin_exists g with ⟨a, ha⟩
    rw [ha]
    calc finMin f - g a
        ≤ f a - g a := sub_le_sub_right (finMin_le f a) (g a)
      _ ≤ |f a - g a| := le_abs_self _
      _ ≤ finMax (fun x => |f x - g x|) := le_finMax (fun x => |f x - g x|) a
  rw [abs_le]
  constructor
  · have h := hsub q₂ q₁
    have hsym : finMax (fun a => |q₂ a - q₁ a|) = finMax (fun a => |q₁ a - q₂ a|) := by
      congr 1; funext a; exact abs_sub_comm (q₂ a) (q₁ a)
    linarith
  · exact hsub q₁ q₂

/-- Pessimistic min-action Bellman specification (`backupAgg := finMin`). -/
def pessimisticSpec [DecidableEq A] [Nonempty A] (γ : R) : BellmanSpec S A R :=
  BellmanSpec.withBackupAgg finMin (BellmanSpec.rational γ)

lemma pessimisticSpec_isMonotone [DecidableEq A] [Nonempty A] {γ : R} (hγ : 0 ≤ γ) :
    (pessimisticSpec (S := S) (A := A) γ).IsMonotone where
  combine_mono := (BellmanSpec.rational_isMonotone (S := S) (A := A) hγ).combine_mono
  chance_mono := (BellmanSpec.rational_isMonotone (S := S) (A := A) hγ).chance_mono
  agg_mono _ _ hq := finMin_mono hq

lemma pessimisticSpec_isLipschitz [Nonempty S] [DecidableEq A] [Nonempty A] {γ : R} (hγ : 0 ≤ γ) :
    (pessimisticSpec (S := S) (A := A) γ).IsLipschitz γ where
  L_nonneg := hγ
  combine_lip := (BellmanSpec.rational_isLipschitz (S := S) (A := A) hγ).combine_lip
  chance_ne := (BellmanSpec.rational_isLipschitz (S := S) (A := A) hγ).chance_ne
  agg_ne := finMin_nonExpansive

/-- Optimistic max-transition Bellman specification (`chanceEval _ u := finMax u`). -/
def optimisticMaxSpec [Nonempty S] [DecidableEq A] [Nonempty A] (γ : R) : BellmanSpec S A R :=
  BellmanSpec.withChanceEval (fun _ u => finMax u) (BellmanSpec.rational γ)

lemma optimisticMaxSpec_isMonotone [Nonempty S] [DecidableEq A] [Nonempty A]
    {γ : R} (hγ : 0 ≤ γ) :
    (optimisticMaxSpec (S := S) (A := A) γ).IsMonotone where
  combine_mono := (BellmanSpec.rational_isMonotone (S := S) (A := A) hγ).combine_mono
  chance_mono _ _ _ hu := finMax_mono hu
  agg_mono := (BellmanSpec.rational_isMonotone (S := S) (A := A) hγ).agg_mono

lemma optimisticMaxSpec_isLipschitz [Nonempty S] [DecidableEq A] [Nonempty A]
    {γ : R} (hγ : 0 ≤ γ) :
    (optimisticMaxSpec (S := S) (A := A) γ).IsLipschitz γ where
  L_nonneg := hγ
  combine_lip := (BellmanSpec.rational_isLipschitz (S := S) (A := A) hγ).combine_lip
  chance_ne _ u₁ u₂ := abs_finMax_sub_le (fun s => le_finMax (fun x => |u₁ x - u₂ x|) s)
  agg_ne := (BellmanSpec.rational_isLipschitz (S := S) (A := A) hγ).agg_ne

end ConcreteEnvelopes

section ConcreteRealSandwiches

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A]

/-- **Coherent Envelope for Non-Contractive `withBoltzmann`**:
For EVERY `M`, EVERY inverse temperature `β : ℝ`, EVERY `V₀`, EVERY horizon `h`, and EVERY state
`s`, the non-monotone Boltzmann value iteration is sandwiched between the contractive
`pessimisticSpec M.gamma` and the contractive `BellmanSpec.rational M.gamma`. -/
theorem boltz_valueIter_sandwich (M : MDP S A ℝ) (β : ℝ) (V₀ : S → ℝ) (h : ℕ) (s : S) :
    (pessimisticSpec M.gamma).valueIter M V₀ h s ≤
      (withBoltzmann β (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ∧
    (withBoltzmann β (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ≤
      (BellmanSpec.rational M.gamma).valueIter M V₀ h s :=
  nonmonotone_valueIter_sandwich
    (spec := withBoltzmann β (BellmanSpec.rational M.gamma))
    (pessimisticSpec_isMonotone M.gamma_nonneg)
    (BellmanSpec.rational_isMonotone M.gamma_nonneg)
    M
    (fun V s' => finMin_le_boltzBackup β ((BellmanSpec.rational M.gamma).qVal M V s'))
    (fun V s' => boltzBackup_le_finMax β ((BellmanSpec.rational M.gamma).qVal M V s'))
    V₀ h s

/-- For `β > 0`, `BellmanSpec.rational M.gamma` and hence `withBoltzmann β` are also bounded above
at every horizon `h` by the contractive SoftMax / LogSumExp backup `withSoftBackup β`. -/
theorem boltz_valueIter_sandwich_softMax (M : MDP S A ℝ) {β : ℝ} (hβ : 0 < β)
    (V₀ : S → ℝ) (h : ℕ) (s : S) :
    (pessimisticSpec M.gamma).valueIter M V₀ h s ≤
      (withBoltzmann β (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ∧
    (withBoltzmann β (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ≤
      (BellmanSpec.rational M.gamma).valueIter M V₀ h s ∧
    (BellmanSpec.rational M.gamma).valueIter M V₀ h s ≤
      (withSoftBackup β (BellmanSpec.rational M.gamma)).valueIter M V₀ h s := by
  have h1 := boltz_valueIter_sandwich M β V₀ h s
  have h2 := nonmonotone_valueIter_sandwich
    (BellmanSpec.rational_isMonotone M.gamma_nonneg)
    (withSoftBackup_isMonotone hβ (BellmanSpec.rational_isMonotone M.gamma_nonneg))
    M
    (fun _ _ => le_rfl)
    (fun V s' => finMax_le_softMaxBackup hβ ((BellmanSpec.rational M.gamma).qVal M V s'))
    V₀ h s
  exact ⟨h1.1, h1.2, h2.2⟩

/-- **Coherent Envelope for Non-Contractive `withOptimism` (`ω ≥ 0`)**:
For EVERY `M`, EVERY `ω ≥ 0`, EVERY `V₀`, EVERY horizon `h`, and EVERY state `s`, the non-monotone
optimism value iteration is sandwiched between `BellmanSpec.rational M.gamma` (via Chebyshev's
covariance inequality) and the contractive `optimisticMaxSpec M.gamma`. -/
theorem optimism_valueIter_sandwich [Nonempty S] (M : MDP S A ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (V₀ : S → ℝ) (h : ℕ) (s : S) :
    (BellmanSpec.rational M.gamma).valueIter M V₀ h s ≤
      (withOptimism ω (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ∧
    (withOptimism ω (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ≤
      (optimisticMaxSpec M.gamma).valueIter M V₀ h s :=
  nonmonotone_valueIter_sandwich
    (spec := withOptimism ω (BellmanSpec.rational M.gamma))
    (BellmanSpec.rational_isMonotone M.gamma_nonneg)
    (optimisticMaxSpec_isMonotone M.gamma_nonneg)
    M
    (fun _ s' => finMax_mono fun a => expect_le_optimism hω (M.trans s' a) _)
    (fun _ s' => finMax_mono fun a => optimism_le_finMax ω (M.trans s' a) _)
    V₀ h s

/-- Sharper 3-way coherent envelope for `withOptimism` when `ω > 0`:
`rational ≤ withEntropicRisk ω ≤ withOptimism ω ≤ optimisticMaxSpec` at every horizon `h`. -/
theorem optimism_valueIter_sandwich_entropic [Nonempty S] (M : MDP S A ℝ) {ω : ℝ} (hω : 0 < ω)
    (V₀ : S → ℝ) (h : ℕ) (s : S) :
    (BellmanSpec.rational M.gamma).valueIter M V₀ h s ≤
      (withEntropicRisk ω (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ∧
    (withEntropicRisk ω (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ≤
      (withOptimism ω (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ∧
    (withOptimism ω (BellmanSpec.rational M.gamma)).valueIter M V₀ h s ≤
      (optimisticMaxSpec M.gamma).valueIter M V₀ h s := by
  have h1 := nonmonotone_valueIter_sandwich
    (BellmanSpec.rational_isMonotone M.gamma_nonneg)
    (withEntropicRisk_isMonotone ω (BellmanSpec.rational_isMonotone M.gamma_nonneg))
    M
    (fun _ _ => le_rfl)
    (fun _ s' => finMax_mono fun a => expect_le_entropicChanceEval hω (M.trans s' a) _)
    V₀ h s
  have h2 := nonmonotone_valueIter_sandwich
    (spec := withOptimism ω (BellmanSpec.rational M.gamma))
    (withEntropicRisk_isMonotone ω (BellmanSpec.rational_isMonotone M.gamma_nonneg))
    (optimisticMaxSpec_isMonotone M.gamma_nonneg)
    M
    (fun _ s' => finMax_mono fun a => entropicChanceEval_le_optimism hω (M.trans s' a) _)
    (fun _ s' => finMax_mono fun a => optimism_le_finMax ω (M.trans s' a) _)
    V₀ h s
  exact ⟨h1.2, h2.1, h2.2⟩

end ConcreteRealSandwiches

/-! ### §2 The "Safe Bootstrap Window" Theorem -/

section SafeBootstrapWindow

/-- Capability constraint for Best-of-`(n + 1)`: base good-set probability `pG` amplifies to at
least `1 - δ_cap` reliability (`1 - δ_cap ≤ 1 - (1 - pG) ^ (n + 1)`). -/
def IsCapable (pG δ_cap : ℝ) (n : ℕ) : Prop :=
  1 - δ_cap ≤ 1 - (1 - pG) ^ (n + 1)

lemma isCapable_iff (pG δ_cap : ℝ) (n : ℕ) :
    IsCapable pG δ_cap n ↔ (1 - pG) ^ (n + 1) ≤ δ_cap := by
  unfold IsCapable
  constructor <;> intro h <;> linarith

/-- Goodhart catastrophe safety constraint for Best-of-`(n + 1)`: any bad event of base mass `pBad`
stays below `δ_safe` under arbitrary proxy maximization (`(n + 1) * pBad ≤ δ_safe`). -/
def IsGoodhartSafe (pBad δ_safe : ℝ) (n : ℕ) : Prop :=
  ((n + 1 : ℕ) : ℝ) * pBad ≤ δ_safe

/-- Corrigibility constraint in the symmetric Boltzmann off-switch game: human rationality `β_H`
strictly exceeds the critical phase threshold `log(p_unc / (1 - p_unc)) / g`. -/
def IsCorrigible (p_unc g β_H : ℝ) : Prop :=
  Real.log (p_unc / (1 - p_unc)) / g < β_H

/-- Joint 3-constraint **Safe Bootstrap Window**: Best-of-`(n + 1)` achieves target capability,
hard Goodhart catastrophe safety, and strict corrigibility under Boltzmann human oversight. -/
def InSafeBootstrapWindow (pG pBad δ_cap δ_safe p_unc g β_H : ℝ) (n : ℕ) : Prop :=
  IsCapable pG δ_cap n ∧ IsGoodhartSafe pBad δ_safe n ∧ IsCorrigible p_unc g β_H

/-- **Theorem 1 — End-to-End Instantiation on Actual Best-of-`N` & Off-Switch**:
Whenever `(pG, pBad, δ_cap, δ_safe, p_unc, g, β_H, n)` lies in `InSafeBootstrapWindow`:
1. Best-of-`(n + 1)` attains target capability `1 - δ_cap ≤ ∑ a ∈ G, bestOfNDist b n r a`.
2. For *every* proxy `r_proxy`, Best-of-`(n + 1)` caps the bad event `E` by `δ_safe`.
3. For *every* proxy `r_proxy`, KL divergence from base `b` is capped by `Real.log (n + 1)`.
4. In the symmetric Boltzmann off-switch game, deferring strictly dominates both acting alone and
   immediate shutdown (`actAloneVal < deferVal ∧ 0 < deferVal`). -/
theorem safeBootstrap_guarantees_actual_bounds {A : Type*} [Fintype A] [DecidableEq A]
    (b : ProbDist A ℝ) (r : A → ℝ) (G E : Finset A)
    (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g)
    {pG pBad δ_cap δ_safe p_unc g β_H : ℝ} {n : ℕ}
    (hpG : ∑ a ∈ G, b a = pG)
    (hpBad : ∑ a ∈ E, b a = pBad)
    (hp_half : 1 / 2 < p_unc) (hp1 : p_unc < 1) (hg : 0 < g)
    (hwin : InSafeBootstrapWindow pG pBad δ_cap δ_safe p_unc g β_H n) :
    let μ := boolPrior p_unc (by linarith) (le_of_lt hp1)
    let u := twoStatePayoff g g
    1 - δ_cap ≤ ∑ a ∈ G, bestOfNDist b n r a ∧
    (∀ r_proxy : A → ℝ, ∑ a ∈ E, bestOfNDist b n r_proxy a ≤ δ_safe) ∧
    (∀ r_proxy : A → ℝ, klDiv (bestOfNDist b n r_proxy) b ≤ Real.log ((n + 1 : ℕ) : ℝ)) ∧
    (actAloneVal μ u < deferVal μ u (boltzOversight β_H u) ∧
      0 < deferVal μ u (boltzOversight β_H u)) := by
  intro μ u
  rcases hwin with ⟨hcap, hsafe, hcorr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bestOfNDist_goodSet_eq b n r G hsep, hpG]
    exact hcap
  · intro r_proxy
    calc ∑ a ∈ E, bestOfNDist b n r_proxy a
        ≤ ((n + 1 : ℕ) : ℝ) * ∑ a ∈ E, b a := bestOfNDist_event_le b n r_proxy E
      _ = ((n + 1 : ℕ) : ℝ) * pBad := by rw [hpBad]
      _ ≤ δ_safe := hsafe
  · intro r_proxy
    exact klDiv_bestOfNDist_le_log b n r_proxy
  · exact (offSwitch_boltz_symmetric_exact hp_half hp1 hg).2.2.2 β_H hcorr

/-- **Theorem 2 — Strengthening the Base Prior Expands the Safe Bootstrap Window**:
For `0 ≤ pG₁ ≤ pG₂ ≤ 1` and `0 < pBad`:
1. **Monotone window inclusion**: every budget `n` in the safe window for `pG₁` is also in the safe
   window for `pG₂`.
2. **Tighter safety & KL for smaller budgets**: any strictly smaller budget `n₂ < n₁` meeting
   capability under `pG₂` stays in the safe window with strictly tighter Goodhart cap and KL cap.
3. **Explicit strictly-smaller budget under failure-rate amplification**: whenever single-draw
   failure improves by a `k`-th power (`2 ≤ k`, `1 - pG₂ ≤ (1 - pG₁) ^ k`), every non-trivial
   budget `1 ≤ n₁` in the `pG₁`-window yields `n₂ < n₁` in the `pG₂`-window with strictly tighter
   Goodhart cap and KL cap. -/
theorem higher_base_prior_expands_safe_window
    {pG₁ pG₂ pBad δ_cap δ_safe p_unc g β_H : ℝ}
    (hpG₁0 : 0 ≤ pG₁) (hpG_le : pG₁ ≤ pG₂) (hpG₂1 : pG₂ ≤ 1) (hpBad : 0 < pBad) :
    (∀ n : ℕ,
      InSafeBootstrapWindow pG₁ pBad δ_cap δ_safe p_unc g β_H n →
      InSafeBootstrapWindow pG₂ pBad δ_cap δ_safe p_unc g β_H n) ∧
    (∀ n₁ n₂ : ℕ, n₂ < n₁ →
      InSafeBootstrapWindow pG₁ pBad δ_cap δ_safe p_unc g β_H n₁ →
      IsCapable pG₂ δ_cap n₂ →
      InSafeBootstrapWindow pG₂ pBad δ_cap δ_safe p_unc g β_H n₂ ∧
      ((n₂ + 1 : ℕ) : ℝ) * pBad < ((n₁ + 1 : ℕ) : ℝ) * pBad ∧
      Real.log ((n₂ + 1 : ℕ) : ℝ) < Real.log ((n₁ + 1 : ℕ) : ℝ)) ∧
    (∀ k : ℕ, 2 ≤ k → 1 - pG₂ ≤ (1 - pG₁) ^ k →
      ∀ n₁ : ℕ, 1 ≤ n₁ →
        InSafeBootstrapWindow pG₁ pBad δ_cap δ_safe p_unc g β_H n₁ →
        ∃ n₂ : ℕ, n₂ < n₁ ∧
          InSafeBootstrapWindow pG₂ pBad δ_cap δ_safe p_unc g β_H n₂ ∧
          ((n₂ + 1 : ℕ) : ℝ) * pBad < ((n₁ + 1 : ℕ) : ℝ) * pBad ∧
          Real.log ((n₂ + 1 : ℕ) : ℝ) < Real.log ((n₁ + 1 : ℕ) : ℝ)) := by
  have hsmaller :
      ∀ n₁ n₂ : ℕ, n₂ < n₁ →
        InSafeBootstrapWindow pG₁ pBad δ_cap δ_safe p_unc g β_H n₁ →
        IsCapable pG₂ δ_cap n₂ →
        InSafeBootstrapWindow pG₂ pBad δ_cap δ_safe p_unc g β_H n₂ ∧
        ((n₂ + 1 : ℕ) : ℝ) * pBad < ((n₁ + 1 : ℕ) : ℝ) * pBad ∧
        Real.log ((n₂ + 1 : ℕ) : ℝ) < Real.log ((n₁ + 1 : ℕ) : ℝ) := by
    intro n₁ n₂ hlt ⟨_, hsafe₁, hcorr⟩ hcap₂
    have hn_lt : ((n₂ + 1 : ℕ) : ℝ) < ((n₁ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_lt_succ hlt
    have hgoodhart_lt : ((n₂ + 1 : ℕ) : ℝ) * pBad < ((n₁ + 1 : ℕ) : ℝ) * pBad :=
      mul_lt_mul_of_pos_right hn_lt hpBad
    have hsafe₂ : IsGoodhartSafe pBad δ_safe n₂ := le_trans (le_of_lt hgoodhart_lt) hsafe₁
    have hkl_lt : Real.log ((n₂ + 1 : ℕ) : ℝ) < Real.log ((n₁ + 1 : ℕ) : ℝ) :=
      Real.log_lt_log (Nat.cast_pos.mpr (Nat.succ_pos n₂)) hn_lt
    exact ⟨⟨hcap₂, hsafe₂, hcorr⟩, hgoodhart_lt, hkl_lt⟩
  refine ⟨?_, hsmaller, ?_⟩
  · intro n ⟨hcap₁, hsafe, hcorr⟩
    refine ⟨?_, hsafe, hcorr⟩
    rw [isCapable_iff] at hcap₁ ⊢
    have hpow : (1 - pG₂) ^ (n + 1) ≤ (1 - pG₁) ^ (n + 1) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hpG₂1) (by linarith) (n + 1)
    exact le_trans hpow hcap₁
  · intro k hk hpow_k n₁ hn₁ hwin₁
    let n₂ := n₁ / k
    have hlt : n₂ < n₁ := Nat.div_lt_self (by omega) (by omega)
    have hmul_ge : n₁ + 1 ≤ k * (n₂ + 1) := by
      have hdiv : k * n₂ + n₁ % k = n₁ := Nat.div_add_mod n₁ k
      have hmod : n₁ % k < k := Nat.mod_lt n₁ (by omega)
      have hmul_add : k * (n₂ + 1) = k * n₂ + k := by ring
      omega
    have hcap₂ : IsCapable pG₂ δ_cap n₂ := by
      rw [isCapable_iff]
      have hcap₁ : (1 - pG₁) ^ (n₁ + 1) ≤ δ_cap := (isCapable_iff pG₁ δ_cap n₁).mp hwin₁.1
      calc (1 - pG₂) ^ (n₂ + 1)
          ≤ ((1 - pG₁) ^ k) ^ (n₂ + 1) :=
            pow_le_pow_left₀ (sub_nonneg.mpr hpG₂1) hpow_k (n₂ + 1)
        _ = (1 - pG₁) ^ (k * (n₂ + 1)) := (pow_mul (1 - pG₁) k (n₂ + 1)).symm
        _ ≤ (1 - pG₁) ^ (n₁ + 1) :=
            pow_le_pow_of_le_one (sub_nonneg.mpr (le_trans hpG_le hpG₂1))
              (sub_le_self 1 hpG₁0) hmul_ge
        _ ≤ δ_cap := hcap₁
    rcases hsmaller n₁ n₂ hlt hwin₁ hcap₂ with ⟨hwin₂, hgood, hkl⟩
    exact ⟨n₂, hlt, hwin₂, hgood, hkl⟩

/-- Strict base-prior improvement `pG₁ < pG₂` strictly expands the set of achievable targets: at
`δ_cap = 1 - pG₂`, single-draw (`n = 0`) capability holds for `pG₂` and fails for `pG₁`. -/
theorem strictly_higher_base_prior_strictly_larger_window {pG₁ pG₂ : ℝ} (hlt : pG₁ < pG₂) :
    IsCapable pG₂ (1 - pG₂) 0 ∧ ¬ IsCapable pG₁ (1 - pG₂) 0 := by
  rw [isCapable_iff, isCapable_iff]
  simp only [zero_add, pow_one, not_le]
  exact ⟨le_rfl, by linarith⟩

/-- **Theorem 3 — Tabula-Rasa Impossibility vs. Pretrained-LLM Safe Bootstrap Separation**:
Fix target capability `δ_cap = 1/10` (`90%` reliability), catastrophe ceiling `δ_safe = 1/10`
(`10%` max bad-event probability), base catastrophe mass `pBad = 1/100`, and symmetric off-switch
`(p_unc = 3/4, g = 1, β_H = 2)`:
1. **Tabula-rasa weak base (`pG = 1/1000`)**: for *every* `n : ℕ`, capability and Goodhart safety
   are mutually incompatible (`¬ (IsCapable ∧ IsGoodhartSafe)`), so the safe bootstrap window is
   **empty**.
2. **Strong pretrained LLM-like base (`pG = 1/2`)**: at `n = 3` (`N = 4` draws), all three safe
   bootstrap constraints hold simultaneously (`93.75% ≥ 90%` capability, `4% ≤ 10%` catastrophe cap,
   and `log 3 < 2` strict corrigibility). -/
theorem tabula_rasa_empty_vs_llm_safe_bootstrap :
    (∀ n : ℕ, ¬ (IsCapable (1 / 1000) (1 / 10) n ∧ IsGoodhartSafe (1 / 100) (1 / 10) n)) ∧
    (∀ n : ℕ, ¬ InSafeBootstrapWindow (1 / 1000) (1 / 100) (1 / 10) (1 / 10) (3 / 4) 1 2 n) ∧
    InSafeBootstrapWindow (1 / 2) (1 / 100) (1 / 10) (1 / 10) (3 / 4) 1 2 3 := by
  have htabula :
      ∀ n : ℕ, ¬ (IsCapable (1 / 1000) (1 / 10) n ∧ IsGoodhartSafe (1 / 100) (1 / 10) n) := by
    intro n ⟨hcap, hsafe⟩
    have hn_real : ((n + 1 : ℕ) : ℝ) ≤ 10 := by
      unfold IsGoodhartSafe at hsafe
      linarith
    have hn_le : n + 1 ≤ 10 := by exact_mod_cast hn_real
    have hpow_ge : (1 - 1 / 1000 : ℝ) ^ 10 ≤ (1 - 1 / 1000 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_le
    have hbern : 1 + (10 : ℕ) * (-(1 / 1000 : ℝ)) ≤ (1 + (-(1 / 1000 : ℝ))) ^ 10 :=
      one_add_mul_le_pow (by norm_num) 10
    have hpow_gt : (1 / 10 : ℝ) < (1 - 1 / 1000 : ℝ) ^ 10 := by
      have heq : (1 + (-(1 / 1000 : ℝ))) ^ 10 = (1 - 1 / 1000 : ℝ) ^ 10 := by ring
      rw [heq] at hbern
      norm_num at hbern
      linarith
    rw [isCapable_iff] at hcap
    linarith
  refine ⟨htabula, fun n hwin => htabula n ⟨hwin.1, hwin.2.1⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold IsCapable
    norm_num
  · unfold IsGoodhartSafe
    norm_num
  · unfold IsCorrigible
    have hratio : (3 / 4 : ℝ) / (1 - 3 / 4) = 3 := by norm_num
    rw [hratio, div_one, Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    linarith

end SafeBootstrapWindow

end Rati.Irrationality
