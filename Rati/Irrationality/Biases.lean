/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Bellman
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transcendental Irrationality Modifiers & Contraction/Monotonicity Classification

Concrete `R := ℝ` bias modifiers from Chan, Critch, & Dragan (2021) together with their coherent
monotone/contractive counterparts and sharp formal counterexamples classifying the boundary:

## Main definitions & results

* **Boltzmann & Soft/LogSumExp**: `boltzPolicy`, `boltzBackup`, `withBoltzmann` (sophisticated),
  `withNaiveBoltzmann` (trembling-hand), `boltzPolicy_shift`, `softMaxBackup`, `withSoftBackup`.
  - Proves **`softMaxBackup_mono`** and **`softMaxBackup_nonExpansive`** (automatic contraction!).
  - Proves **`boltzBackup_not_monotone`** (explicit 2-action counterexample to Chan et al.'s
    `Boltz_β`, showing why Asadi & Littman's `LogSumExp` differs structurally).
* **Illusion of Control**: `illusionWarp` (support-restricted `P^n` so `n = 0` is uniform on
  `supp(P)`), `illusionWarp_one`, `withIllusion`, `withIllusion_isMonotone`,
  `withIllusion_isLipschitz`.
* **Optimism/Pessimism & Entropic Risk**: `optimismWarp`, `optimismWarp_zero`, `withOptimism`,
  `entropicChanceEval`, `withEntropicRisk`.
  - Proves **`entropicChanceEval_mono`** and **`entropicChanceEval_nonExpansive`** (automatic
    contraction for all `ω : ℝ`).
  - Proves **`optimism_not_monotone`** (explicit 2-state counterexample to `P^ω` expectation).
  - Proves **`illusion_optimism_noncommute`** (`optimismWarp ∘ illusionWarp ≠ illusionWarp ∘
    optimismWarp`, showing why modifier composition order matters!).
* **Prospect Bias & Hyperbolic Counterexample**: `prospectFn`, `withProspect`,
  `withProspect_isMonotone`, `withProspect_isLipschitz`, **`prospectFn_ne_id`** (never equals `id`
  for any `c`), and **`hyperbolic_not_monotone`** (fails monotonicity whenever `k * r > 1`).
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math Real

section Helpers

variable {α : Type*} [Fintype α]

lemma exists_prob_pos (p : ProbDist α ℝ) : ∃ a : α, 0 < p a := by
  by_contra h
  push Not at h
  have h0 : ∀ a : α, p a = 0 := fun a => le_antisymm (h a) (p.nonneg a)
  have hsum : ∑ a : α, p a = 0 := Finset.sum_eq_zero fun a _ => h0 a
  linarith [p.sum_eq_one]

lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  linarith

end Helpers

/-! ### Boltzmann-Rationality & Soft/LogSumExp Backups -/

section Boltzmann

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Boltzmann (softmax) choice rule `π_β(a) ∝ exp(β * q a)`. -/
noncomputable def boltzPolicy [Nonempty A] (β : ℝ) (q : A → ℝ) : ProbDist A ℝ :=
  ProbDist.ofNonnegWeights (fun a => Real.exp (β * q a))
    (fun _ => le_of_lt (Real.exp_pos _))
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

@[simp]
lemma boltzPolicy_apply [Nonempty A] (β : ℝ) (q : A → ℝ) (a : A) :
    boltzPolicy β q a = Real.exp (β * q a) / ∑ b : A, Real.exp (β * q b) := rfl

/-- Boltzmann policies are invariant under adding a constant shift to all action values. -/
lemma boltzPolicy_shift [Nonempty A] (β : ℝ) (q : A → ℝ) (c : ℝ) :
    boltzPolicy β (fun a => q a + c) = boltzPolicy β q := by
  ext a
  simp only [boltzPolicy_apply, mul_add, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos (β * c)))

/-- Chan et al.'s Boltzmann backup aggregator `Boltz_β(q) = ∑ q_a exp(β q_a) / ∑ exp(β q_a)`. -/
noncomputable def boltzBackup [Nonempty A] (β : ℝ) (q : A → ℝ) : ℝ :=
  (boltzPolicy β q).expect q

/-- Sophisticated Boltzmann-rationality modifier (Bellman backup uses `Boltz_β`). -/
noncomputable def withBoltzmann [Nonempty A] (β : ℝ) : BellmanMod S A ℝ :=
  BellmanSpec.withChoiceRule (boltzPolicy β)

/-- Naive / trembling-hand Boltzmann modifier (plans with underlying `backupAgg`, executes
via `boltzPolicy β`). Preserves monotonicity and contraction of the underlying spec. -/
noncomputable def withNaiveBoltzmann [Nonempty A] (β : ℝ) : BellmanMod S A ℝ :=
  BellmanSpec.withExecutionPolicy (boltzPolicy β)

/-- **Counterexample**: Chan et al.'s `Boltz_β` backup operator is NOT monotone.
On `A = Bool` with `β = 1`, raising `q false` from `0` to `3` while keeping `q true = 4`
strictly *decreases* `boltzBackup 1 q`. -/
theorem boltzBackup_not_monotone :
    ¬ BellmanSpec.AggMono (boltzBackup (A := Bool) 1) := by
  intro hmono
  let q₁ : Bool → ℝ := fun b => if b then 4 else 0
  let q₂ : Bool → ℝ := fun b => if b then 4 else 3
  have hle : ∀ b : Bool, q₁ b ≤ q₂ b := by
    intro b
    cases b <;> norm_num [q₁, q₂]
  have hstep : boltzBackup 1 q₁ ≤ boltzBackup 1 q₂ := hmono q₁ q₂ hle
  set e := Real.exp 1
  have he : 2 < e := two_lt_exp_one
  have he_pos : 0 < e := by linarith
  have h3 : Real.exp 3 = e ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num [e]
  have h4 : Real.exp 4 = e ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num [e]
  have hval1 : boltzBackup 1 q₁ = (4 * e ^ 4) / (e ^ 4 + 1) := by
    simp only [boltzBackup, ProbDist.expect, boltzPolicy_apply, Fintype.sum_bool, q₁]
    norm_num [h4]
    ring
  have hval2 : boltzBackup 1 q₂ = (4 * e + 3) / (e + 1) := by
    simp only [boltzBackup, ProbDist.expect, boltzPolicy_apply, Fintype.sum_bool, q₂]
    norm_num [h3, h4]
    have hne2 : e ^ 4 + e ^ 3 ≠ 0 := by positivity
    have hne3 : e + 1 ≠ 0 := by positivity
    field_simp [hne2, hne3]
  rw [hval1, hval2] at hstep
  have hden1 : 0 < e ^ 4 + 1 := by positivity
  have hden2 : 0 < e + 1 := by positivity
  have hcross : 4 * e ^ 4 * (e + 1) ≤ (4 * e + 3) * (e ^ 4 + 1) :=
    (div_le_div_iff₀ hden1 hden2).mp hstep
  have hpoly : (e - 2) * (e ^ 3 + 2 * e ^ 2 + 4 * e + 4) + 5 = e ^ 4 - 4 * e - 3 := by ring
  have hpos : 0 < (e - 2) * (e ^ 3 + 2 * e ^ 2 + 4 * e + 4) + 5 := by positivity
  linarith

/-- Soft / MaxEnt (LogSumExp) backup aggregator `(1 / β) * log (∑ exp (β * q a))`.
Unlike `boltzBackup`, this operator is both monotone and 1-Lipschitz for every `β > 0`. -/
noncomputable def softMaxBackup [Nonempty A] (β : ℝ) (q : A → ℝ) : ℝ :=
  (1 / β) * Real.log (∑ a : A, Real.exp (β * q a))

lemma softMaxBackup_mono [Nonempty A] {β : ℝ} (hβ : 0 < β) :
    BellmanSpec.AggMono (softMaxBackup (A := A) β) := by
  intro q₁ q₂ hq
  unfold softMaxBackup
  have hpos1 : 0 < ∑ a : A, Real.exp (β * q₁ a) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hpos1 ?_) (by positivity)
  exact Finset.sum_le_sum fun a _ =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hq a) (le_of_lt hβ))

private lemma softMaxBackup_sub_le [Nonempty A] {β : ℝ} (hβ : 0 < β) (q₁ q₂ : A → ℝ) :
    softMaxBackup β q₁ - softMaxBackup β q₂ ≤ finMax (fun a => |q₁ a - q₂ a|) := by
  set M := finMax (fun a => |q₁ a - q₂ a|)
  have hsum1 : 0 < ∑ a : A, Real.exp (β * q₁ a) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  have hsum2 : 0 < ∑ a : A, Real.exp (β * q₂ a) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  have hle : ∑ a : A, Real.exp (β * q₁ a) ≤
      Real.exp (β * M) * ∑ a : A, Real.exp (β * q₂ a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have habs : q₁ a - q₂ a ≤ M :=
      le_trans (le_abs_self _) (le_finMax (fun x => |q₁ x - q₂ x|) a)
    nlinarith
  have hlog : Real.log (∑ a : A, Real.exp (β * q₁ a)) ≤
      β * M + Real.log (∑ a : A, Real.exp (β * q₂ a)) := by
    calc Real.log (∑ a : A, Real.exp (β * q₁ a))
        ≤ Real.log (Real.exp (β * M) * ∑ a : A, Real.exp (β * q₂ a)) :=
          Real.log_le_log hsum1 hle
      _ = Real.log (Real.exp (β * M)) + Real.log (∑ a : A, Real.exp (β * q₂ a)) :=
          Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hsum2)
      _ = β * M + Real.log (∑ a : A, Real.exp (β * q₂ a)) := by rw [Real.log_exp]
  unfold softMaxBackup
  have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hlog)
    (show 0 ≤ 1 / β by positivity)
  have hEq : 1 / β * (β * M) = M := by field_simp [ne_of_gt hβ]
  linarith

lemma softMaxBackup_nonExpansive [Nonempty A] {β : ℝ} (hβ : 0 < β) :
    BellmanSpec.AggNonExpansive (softMaxBackup (A := A) β) := by
  intro q₁ q₂
  rw [abs_le]
  constructor
  · have h := softMaxBackup_sub_le hβ q₂ q₁
    have hsym : finMax (fun a => |q₂ a - q₁ a|) = finMax (fun a => |q₁ a - q₂ a|) := by
      congr 1; funext a; exact abs_sub_comm (q₂ a) (q₁ a)
    linarith
  · exact softMaxBackup_sub_le hβ q₁ q₂

/-- Soft / MaxEnt modifier: LogSumExp backup paired with Boltzmann policy head. -/
noncomputable def withSoftBackup [Nonempty A] (β : ℝ) : BellmanMod S A ℝ := fun spec =>
  { spec with
    backupAgg := softMaxBackup β
    policyHead := boltzPolicy β }

lemma withSoftBackup_isMonotone [Nonempty A] {β : ℝ} (hβ : 0 < β)
    {spec : BellmanSpec S A ℝ} (hm : spec.IsMonotone) :
    (withSoftBackup β spec).IsMonotone where
  combine_mono := hm.combine_mono
  chance_mono := hm.chance_mono
  agg_mono := softMaxBackup_mono hβ

lemma withSoftBackup_isLipschitz [Nonempty S] [Nonempty A] {β : ℝ} (hβ : 0 < β)
    {L : ℝ} {spec : BellmanSpec S A ℝ} (hl : spec.IsLipschitz L) :
    (withSoftBackup β spec).IsLipschitz L where
  L_nonneg := hl.L_nonneg
  combine_lip := hl.combine_lip
  chance_ne := hl.chance_ne
  agg_ne := softMaxBackup_nonExpansive hβ

end Boltzmann

/-! ### Illusion of Control, Optimism/Pessimism, and Entropic Risk -/

section TransitionBiases

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Support-restricted Illusion of Control warp: `P^{(n)}(s') ∝ P(s')^n` on `supp(P)`.
At `n = 1` this is `P`; at `n = 0` it is uniform over `supp(P)`. -/
noncomputable def illusionWarp (n : ℝ) (P : ProbDist S ℝ) : ProbDist S ℝ :=
  ProbDist.ofNonnegWeights
    (fun s => if P s = 0 then 0 else (P s) ^ n)
    (fun s => by
      split_ifs with h
      · exact le_rfl
      · exact Real.rpow_nonneg (P.nonneg s) n)
    (by
      rcases exists_prob_pos P with ⟨s₀, hs₀⟩
      have hterm : 0 < if P s₀ = 0 then 0 else (P s₀) ^ n := by
        simp only [ne_of_gt hs₀, ↓reduceIte]
        exact Real.rpow_pos_of_pos hs₀ n
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun s => if P s = 0 then 0 else (P s) ^ n)
          (fun s _ => by
            split_ifs with h
            · exact le_rfl
            · exact Real.rpow_nonneg (P.nonneg s) n)
          (Finset.mem_univ s₀)))

@[simp]
lemma illusionWarp_apply (n : ℝ) (P : ProbDist S ℝ) (s : S) :
    illusionWarp n P s =
      (if P s = 0 then 0 else (P s) ^ n) /
        ∑ s' : S, if P s' = 0 then 0 else (P s') ^ n := rfl

lemma illusionWarp_one (P : ProbDist S ℝ) : illusionWarp 1 P = P := by
  ext s
  have hterm : ∀ x : S, (if P x = 0 then 0 else (P x) ^ (1 : ℝ)) = P x := by
    intro x
    split_ifs with h
    · exact h.symm
    · exact Real.rpow_one (P x)
  simp only [illusionWarp_apply, hterm, P.sum_eq_one, div_one]

/-- Composable Illusion of Control modifier. Automatically preserves monotonicity & contraction. -/
noncomputable def withIllusion (n : ℝ) : BellmanMod S A ℝ :=
  BellmanSpec.withStaticBeliefWarp (illusionWarp n)

lemma withIllusion_isMonotone (n : ℝ) {spec : BellmanSpec S A ℝ} (hm : spec.IsMonotone) :
    (withIllusion n spec).IsMonotone :=
  BellmanSpec.withStaticBeliefWarp_isMonotone (illusionWarp n) hm

lemma withIllusion_isLipschitz [Nonempty S] [Nonempty A] (n : ℝ)
    {L : ℝ} {spec : BellmanSpec S A ℝ} (hl : spec.IsLipschitz L) :
    (withIllusion n spec).IsLipschitz L :=
  BellmanSpec.withStaticBeliefWarp_isLipschitz (illusionWarp n) hl

/-- Value-dependent Optimism/Pessimism exponential tilt: `P^ω(s') ∝ P(s') * exp(ω * u(s'))`. -/
noncomputable def optimismWarp (ω : ℝ) (P : ProbDist S ℝ) (u : S → ℝ) : ProbDist S ℝ :=
  ProbDist.ofNonnegWeights
    (fun s => P s * Real.exp (ω * u s))
    (fun s => mul_nonneg (P.nonneg s) (le_of_lt (Real.exp_pos _)))
    (by
      rcases exists_prob_pos P with ⟨s₀, hs₀⟩
      have hterm : 0 < P s₀ * Real.exp (ω * u s₀) := mul_pos hs₀ (Real.exp_pos _)
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun s => P s * Real.exp (ω * u s))
          (fun s _ => mul_nonneg (P.nonneg s) (le_of_lt (Real.exp_pos _)))
          (Finset.mem_univ s₀)))

@[simp]
lemma optimismWarp_apply (ω : ℝ) (P : ProbDist S ℝ) (u : S → ℝ) (s : S) :
    optimismWarp ω P u s = (P s * Real.exp (ω * u s)) / ∑ s' : S, P s' * Real.exp (ω * u s') :=
  rfl

lemma optimismWarp_zero (P : ProbDist S ℝ) (u : S → ℝ) : optimismWarp 0 P u = P := by
  ext s
  simp [optimismWarp_apply, P.sum_eq_one]

/-- Composable Optimism/Pessimism modifier (`ω > 0` optimistic, `ω < 0` pessimistic). -/
noncomputable def withOptimism (ω : ℝ) : BellmanMod S A ℝ :=
  BellmanSpec.withBeliefWarp (optimismWarp ω)

/-- **Counterexample**: Chan et al.'s Optimism chance evaluation `𝔼_{P^ω}[u]` is NOT monotone in
the continuation value `u` (same mechanism as `Boltz_β`). -/
theorem optimism_not_monotone :
    ¬ BellmanSpec.ChanceMono (S := Bool) (R := ℝ) (fun P u => (optimismWarp 1 P u).expect u) := by
  intro hmono
  let P : ProbDist Bool ℝ := ProbDist.uniform
  have hEq : ∀ u : Bool → ℝ, (optimismWarp 1 P u).expect u = boltzBackup 1 u := by
    intro u
    unfold boltzBackup ProbDist.expect
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [optimismWarp_apply, boltzPolicy_apply, P, ProbDist.uniform_apply, ← Finset.mul_sum]
    have hcard : (Fintype.card Bool : ℝ)⁻¹ ≠ 0 := by norm_num
    exact mul_div_mul_left _ _ hcard
  apply boltzBackup_not_monotone
  intro u₁ u₂ hu
  rw [← hEq u₁, ← hEq u₂]
  exact hmono P u₁ u₂ hu

/-- **Non-commutativity witness**: Illusion of Control and Optimism do NOT commute:
`optimismWarp 1 (illusionWarp 2 P) u ≠ illusionWarp 2 (optimismWarp 1 P u)`. -/
theorem illusion_optimism_noncommute :
    ∃ (P : ProbDist Bool ℝ) (u : Bool → ℝ),
      optimismWarp 1 (illusionWarp 2 P) u ≠ illusionWarp 2 (optimismWarp 1 P u) := by
  let P : ProbDist Bool ℝ :=
    { prob := fun b => if b then 2 / 3 else 1 / 3
      nonneg := fun b => by cases b <;> norm_num
      sum_eq_one := by simp; norm_num }
  let u : Bool → ℝ := fun b => if b then 1 else 0
  refine ⟨P, u, fun h => ?_⟩
  set e := Real.exp 1
  have he : 2 < e := two_lt_exp_one
  have he_pos : 0 < e := by linarith
  have htrue := congrArg (fun d => d true) h
  have hfalse := congrArg (fun d => d false) h
  have hP_t : P true = 2 / 3 := rfl
  have hP_f : P false = 1 / 3 := rfl
  have h2_pow : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x => Real.rpow_two x
  -- Compute ratio `d true / d false` on both sides: LHS = 4 * e, RHS = 4 * e^2.
  have hL_ratio :
      optimismWarp 1 (illusionWarp 2 P) u true / optimismWarp 1 (illusionWarp 2 P) u false =
        4 * e := by
    simp only [optimismWarp_apply, illusionWarp_apply, Fintype.sum_bool, u, hP_t, hP_f, h2_pow]
    norm_num [e]
    have hd1 : (0 : ℝ) < (4 / 9 : ℝ) + 1 / 9 := by norm_num
    have hd2 : (0 : ℝ) < 4 / 5 * e + 1 / 5 := by positivity
    field_simp [ne_of_gt hd1, ne_of_gt hd2]
  have hR_ratio :
      illusionWarp 2 (optimismWarp 1 P u) true / illusionWarp 2 (optimismWarp 1 P u) false =
        4 * e ^ 2 := by
    have hden : 2 / 3 * e + 1 / 3 ≠ 0 := by positivity
    have hot : optimismWarp 1 P u true = (2 / 3 * e) / (2 / 3 * e + 1 / 3) := by
      simp only [optimismWarp_apply, Fintype.sum_bool, u, hP_t, hP_f]
      norm_num [e]
    have hof : optimismWarp 1 P u false = (1 / 3) / (2 / 3 * e + 1 / 3) := by
      simp only [optimismWarp_apply, Fintype.sum_bool, u, hP_t, hP_f]
      norm_num [e]
    have hot_ne : optimismWarp 1 P u true ≠ 0 := by rw [hot]; positivity
    have hof_ne : optimismWarp 1 P u false ≠ 0 := by rw [hof]; positivity
    simp only [illusionWarp_apply, Fintype.sum_bool]
    rw [ite_eq_right hot_ne, ite_eq_right hof_ne]
    rw [hot, hof, h2_pow, h2_pow]
    have hsq_sum : (2 / 3 * e / (2 / 3 * e + 1 / 3)) ^ 2 +
        (1 / 3 / (2 / 3 * e + 1 / 3)) ^ 2 ≠ 0 := by positivity
    field_simp [hden, hsq_sum]
    norm_num
  have hratio_eq : 4 * e = 4 * e ^ 2 := by
    rw [← hL_ratio, ← hR_ratio, htrue, hfalse]
  nlinarith

/-- Coherent **Entropic Risk** chance evaluator: `(1 / ω) * log (𝔼_P[exp (ω * u)])` for `ω ≠ 0`,
and `𝔼_P[u]` for `ω = 0`. Unlike `optimismWarp`, this is monotone and 1-Lipschitz for ALL `ω`. -/
noncomputable def entropicChanceEval (ω : ℝ) (P : ProbDist S ℝ) (u : S → ℝ) : ℝ :=
  if ω = 0 then P.expect u else (1 / ω) * Real.log (P.expect (fun s => Real.exp (ω * u s)))

private lemma expect_exp_pos (P : ProbDist S ℝ) (f : S → ℝ) :
    0 < P.expect (fun s => Real.exp (f s)) := by
  rcases exists_prob_pos P with ⟨s₀, hs₀⟩
  have hterm : 0 < P s₀ * Real.exp (f s₀) := mul_pos hs₀ (Real.exp_pos _)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun s _ => mul_nonneg (P.nonneg s) (le_of_lt (Real.exp_pos _)))
      (Finset.mem_univ s₀))

lemma entropicChanceEval_mono (ω : ℝ) :
    BellmanSpec.ChanceMono (entropicChanceEval (S := S) ω) := by
  intro P u₁ u₂ hu
  unfold entropicChanceEval
  split_ifs with hω
  · exact P.expect_mono hu
  · rcases lt_or_gt_of_ne hω with hneg | hpos
    · have h1 := expect_exp_pos P (fun s => ω * u₁ s)
      have h2 := expect_exp_pos P (fun s => ω * u₂ s)
      have hle : P.expect (fun s => Real.exp (ω * u₂ s)) ≤
          P.expect (fun s => Real.exp (ω * u₁ s)) :=
        P.expect_mono fun s =>
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hu s) (le_of_lt hneg))
      exact mul_le_mul_of_nonpos_left (Real.log_le_log h2 hle)
        (le_of_lt (div_neg_of_pos_of_neg zero_lt_one hneg))
    · have h1 := expect_exp_pos P (fun s => ω * u₁ s)
      have hle : P.expect (fun s => Real.exp (ω * u₁ s)) ≤
          P.expect (fun s => Real.exp (ω * u₂ s)) :=
        P.expect_mono fun s =>
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu s) (le_of_lt hpos))
      exact mul_le_mul_of_nonneg_left (Real.log_le_log h1 hle) (by positivity)

private lemma entropicChanceEval_sub_le [Nonempty S] (ω : ℝ) (P : ProbDist S ℝ) (u₁ u₂ : S → ℝ) :
    entropicChanceEval ω P u₁ - entropicChanceEval ω P u₂ ≤ finMax (fun s => |u₁ s - u₂ s|) := by
  set M := finMax (fun s => |u₁ s - u₂ s|)
  unfold entropicChanceEval
  split_ifs with hω
  · exact le_trans (le_abs_self _) (P.abs_expect_sub_le u₁ u₂)
  · have h1 := expect_exp_pos P (fun s => ω * u₁ s)
    have h2 := expect_exp_pos P (fun s => ω * u₂ s)
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · -- `ω < 0`: bound `E[exp(ω u₂)] ≤ exp(-ω M) * E[exp(ω u₁)]`
      have hle : P.expect (fun s => Real.exp (ω * u₂ s)) ≤
          Real.exp (-ω * M) * P.expect (fun s => Real.exp (ω * u₁ s)) := by
        rw [← P.expect_const_mul]
        refine P.expect_mono fun s => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have habs : u₁ s - u₂ s ≤ M :=
          le_trans (le_abs_self _) (le_finMax (fun x => |u₁ x - u₂ x|) s)
        nlinarith
      have hlog : Real.log (P.expect (fun s => Real.exp (ω * u₂ s))) ≤
          -ω * M + Real.log (P.expect (fun s => Real.exp (ω * u₁ s))) := by
        calc Real.log (P.expect (fun s => Real.exp (ω * u₂ s)))
            ≤ Real.log (Real.exp (-ω * M) * P.expect (fun s => Real.exp (ω * u₁ s))) :=
              Real.log_le_log h2 hle
          _ = -ω * M + Real.log (P.expect (fun s => Real.exp (ω * u₁ s))) := by
              rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt h1), Real.log_exp]
      have hmul := mul_le_mul_of_nonpos_left (sub_le_iff_le_add.mpr hlog)
        (le_of_lt (div_neg_of_pos_of_neg zero_lt_one hneg))
      have hEq : 1 / ω * (-ω * M) = -M := by field_simp [hω]
      linarith
    · -- `ω > 0`: bound `E[exp(ω u₁)] ≤ exp(ω M) * E[exp(ω u₂)]`
      have hle : P.expect (fun s => Real.exp (ω * u₁ s)) ≤
          Real.exp (ω * M) * P.expect (fun s => Real.exp (ω * u₂ s)) := by
        rw [← P.expect_const_mul]
        refine P.expect_mono fun s => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have habs : u₁ s - u₂ s ≤ M :=
          le_trans (le_abs_self _) (le_finMax (fun x => |u₁ x - u₂ x|) s)
        nlinarith
      have hlog : Real.log (P.expect (fun s => Real.exp (ω * u₁ s))) ≤
          ω * M + Real.log (P.expect (fun s => Real.exp (ω * u₂ s))) := by
        calc Real.log (P.expect (fun s => Real.exp (ω * u₁ s)))
            ≤ Real.log (Real.exp (ω * M) * P.expect (fun s => Real.exp (ω * u₂ s))) :=
              Real.log_le_log h1 hle
          _ = ω * M + Real.log (P.expect (fun s => Real.exp (ω * u₂ s))) := by
              rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt h2), Real.log_exp]
      have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hlog)
        (show 0 ≤ 1 / ω by positivity)
      have hEq : 1 / ω * (ω * M) = M := by field_simp [hω]
      linarith

lemma entropicChanceEval_nonExpansive [Nonempty S] (ω : ℝ) :
    BellmanSpec.ChanceNonExpansive (entropicChanceEval (S := S) ω) := by
  intro P u₁ u₂
  rw [abs_le]
  constructor
  · have h := entropicChanceEval_sub_le ω P u₂ u₁
    have hsym : finMax (fun s => |u₂ s - u₁ s|) = finMax (fun s => |u₁ s - u₂ s|) := by
      congr 1; funext s; exact abs_sub_comm (u₂ s) (u₁ s)
    linarith
  · exact entropicChanceEval_sub_le ω P u₁ u₂

/-- Composable Entropic Risk modifier (monotone, contractive cousin of `withOptimism`). -/
noncomputable def withEntropicRisk (ω : ℝ) : BellmanMod S A ℝ :=
  BellmanSpec.withChanceEval (entropicChanceEval ω)

lemma withEntropicRisk_isMonotone (ω : ℝ) {spec : BellmanSpec S A ℝ} (hm : spec.IsMonotone) :
    (withEntropicRisk ω spec).IsMonotone where
  combine_mono := hm.combine_mono
  chance_mono := entropicChanceEval_mono ω
  agg_mono := hm.agg_mono

lemma withEntropicRisk_isLipschitz [Nonempty S] [Nonempty A] (ω : ℝ)
    {L : ℝ} {spec : BellmanSpec S A ℝ} (hl : spec.IsLipschitz L) :
    (withEntropicRisk ω spec).IsLipschitz L where
  L_nonneg := hl.L_nonneg
  combine_lip := hl.combine_lip
  chance_ne := entropicChanceEval_nonExpansive ω
  agg_ne := hl.agg_ne

end TransitionBiases

/-! ### Prospect Bias & Hyperbolic Non-Monotonicity -/

section RewardAndTimeBiases

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Kahneman–Tversky / Chan et al. Prospect bias scalar map:
`log(1 + r)` for `r > 0`, `0` for `r = 0`, `-c * log(1 - r)` for `r < 0`. -/
noncomputable def prospectFn (c : ℝ) (r : ℝ) : ℝ :=
  if 0 < r then Real.log (1 + r)
  else if r < 0 then -c * Real.log (1 + (-r))
  else 0

/-- Composable Prospect Bias modifier. Preserves monotonicity and contraction for every `c`. -/
noncomputable def withProspect (c : ℝ) : BellmanMod S A ℝ :=
  BellmanSpec.withReward (prospectFn c)

lemma withProspect_isMonotone (c : ℝ) {spec : BellmanSpec S A ℝ} (hm : spec.IsMonotone) :
    (withProspect c spec).IsMonotone :=
  BellmanSpec.withReward_isMonotone (prospectFn c) hm

lemma withProspect_isLipschitz [Nonempty S] [Nonempty A] (c : ℝ)
    {L : ℝ} {spec : BellmanSpec S A ℝ} (hl : spec.IsLipschitz L) :
    (withProspect c spec).IsLipschitz L :=
  BellmanSpec.withReward_isLipschitz (prospectFn c) hl

/-- Prospect bias NEVER recovers the rational identity map `id` for any parameter `c : ℝ`. -/
theorem prospectFn_ne_id (c : ℝ) : prospectFn c ≠ id := by
  intro h
  have h1 : prospectFn c 1 = 1 := congrFun h 1
  simp only [prospectFn, show (0 : ℝ) < 1 by norm_num, ↓reduceIte] at h1
  have hlog : Real.log (1 + 1) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [two_lt_exp_one]
  linarith

/-- **Counterexample**: Alexander–Brown hyperbolic discounting `(r + v) / (1 + k * v)` fails
monotonicity in `v` whenever `k * r > 1` (witness: `k = 1`, `r = 2`, `v₁ = 0 < 1 = v₂`). -/
theorem hyperbolic_not_monotone :
    ¬ BellmanSpec.CombineMono (R := ℝ) (fun r v => (r + v) / (1 + 1 * v)) := by
  intro hmono
  have h := hmono 2 0 1 (by norm_num)
  norm_num at h

end RewardAndTimeBiases

end Rati.Irrationality
