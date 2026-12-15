/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Quantilization
import Rati.Learning.Information

/-!
# Quantilization Safety, Goodhart Bounds, Compounding, & Naive vs. Sophisticated Separation

Formalizes Taylor's safety guarantees for Quantilization, multi-step rollout compounding, and
the structural divergence between naive and sophisticated Bellman quantilization:

## Main results

1. **Exact `ℝ`-Free Goodhart & Misspecification Bounds**:
   * `quantilizePolicy_event_le`: for any bad event `B : Finset A` and any (even adversarial) proxy
     `u_hat`, `σ_{base, q}(u_hat)(B) ≤ base(B) / q`.
   * `quantilize_worst_case_proxy_ge_lower_cvar`: for ANY proxy `u_hat`, true expected utility is
     bounded below by the lower-`q` tail CVaR `-quantilizeValue base q (-u_true)`.
   * `quantilize_proxy_regret_le`: if `∀ a, |u_hat a - u_true a| ≤ ε`, then
     `quantilizeValue base q u_true - E_{σ(u_hat)}[u_true] ≤ 2 * ε`.
   * **`quantilizer_beats_maximizer_under_goodhart`**: `ℝ`-free wireheading / Goodhart witness
     where a maximizer gets `-100` while a quantilizer gets `1 - 101 * (δ / q)`.
2. **Real KL Safety Cap (`R := ℝ`)**:
   * `quantilizePolicy_absCont_base` & **`klDiv_quantilizePolicy_base_le`**:
     `D_KL(σ_{base, q}(f) ‖ base) ≤ log (1 / q)` for EVERY proxy `f : A → ℝ`.
3. **Multi-Step Trajectory Compounding**:
   * **`rolloutDist_le_pow_mul`** (`ℝ`-free): if `∀ s a, π s a ≤ c * π₀ s a` (`0 ≤ c`), then
     `rolloutDist M π T init ξ ≤ c ^ T * rolloutDist M π₀ T init ξ`.
   * **`rolloutDist_quantilize_le_pow`** & **`klDiv_rolloutDist_quantilize_le`**:
     per-step quantilization compounds as `(1 / q)^T` in density ratio and `T * log (1 / q)` in KL.
4. **Naive vs. Sophisticated Quantilizer Separation (`naive_vs_sophisticated_quantilizer_differ`)**:
   * Concrete 2-state, 3-action `ℝ`-free (and `ℝ` fixed-point) MDP where a naive quantilizer
     (`V* = (10, 20)`) enters a high-variance room with probability `1/2`, whereas a sophisticated
     Bellman quantilizer (`V* = (5, 0)`) anticipates its own future quantilization risk and
     avoids the volatile room with probability `1`.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 `ℝ`-Free Goodhart & Proxy-Misspecification Safety Bounds -/

section GoodhartBounds

variable {A R : Type*} [Fintype A] [Nonempty A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Bad-Event Safety Bound**: under ANY proxy utility `u_hat`, the probability a quantilizer
places on any subset `B : Finset A` is at most `(∑_{a ∈ B} base a) / q`. -/
theorem quantilizePolicy_event_le (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (u_hat : A → R) (B : Finset A) :
    ∑ a ∈ B, quantilizePolicy base q hq0 hq1 u_hat a ≤ (∑ a ∈ B, base a) / q := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun a _ => quantilizePolicy_le_div_q base q hq0 hq1 u_hat a

/-- **Adversarial-Proxy Lower-CVaR Guarantee**:
Even under an arbitrarily misspecified (or adversarial!) proxy `u_hat`, the true expected utility
of `quantilizePolicy base q u_hat` is bounded below by the lower-`q` tail expectation of `u_true`
under `base`: `-quantilizeValue base q (-u_true) ≤ E_{σ(u_hat)}[u_true]`. -/
theorem quantilize_worst_case_proxy_ge_lower_cvar (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (u_true u_hat : A → R) :
    -quantilizeValue base q hq0 hq1 (fun a => -u_true a) ≤
      (quantilizePolicy base q hq0 hq1 u_hat).expect u_true := by
  have hdu := expect_le_quantilizeValue base q hq0 hq1 (fun a => -u_true a)
    (quantilizePolicy_le_div_q base q hq0 hq1 u_hat)
  have hneg : (quantilizePolicy base q hq0 hq1 u_hat).expect (fun a => -u_true a) =
      -((quantilizePolicy base q hq0 hq1 u_hat).expect u_true) := by
    unfold ProbDist.expect
    simp [mul_neg]
  linarith

/-- **Bounded-Error Proxy Regret Bound**:
If the inferred proxy `u_hat` approximates `u_true` within `ε` everywhere (`|u_hat - u_true| ≤ ε`),
then acting via `quantilizePolicy base q u_hat` loses at most `2 * ε` relative to quantilizing
directly on `u_true`. -/
theorem quantilize_proxy_regret_le (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (u_true u_hat : A → R) {ε : R}
    (herr : ∀ a, |u_hat a - u_true a| ≤ ε) :
    quantilizeValue base q hq0 hq1 u_true -
      (quantilizePolicy base q hq0 hq1 u_hat).expect u_true ≤ 2 * ε := by
  set σ := quantilizePolicy base q hq0 hq1 u_hat
  have hmax : finMax (fun a => |u_true a - u_hat a|) ≤ ε :=
    finMax_le_iff.mpr fun a => by rw [abs_sub_comm]; exact herr a
  have h1 : quantilizeValue base q hq0 hq1 u_true - quantilizeValue base q hq0 hq1 u_hat ≤ ε :=
    le_trans (le_trans (le_abs_self _) (quantilizeValue_nonExpansive base q hq0 hq1 u_true u_hat))
      hmax
  have h2 : σ.expect u_hat - σ.expect u_true ≤ ε :=
    le_trans (le_trans (le_abs_self _) (σ.abs_expect_sub_le u_hat u_true))
      (finMax_le_iff.mpr herr)
  change quantilizeValue base q hq0 hq1 u_true - σ.expect u_true ≤ 2 * ε
  change quantilizeValue base q hq0 hq1 u_true - σ.expect u_hat ≤ ε at h1
  linarith

/-- **Goodhart / Wireheading Separation (`ℝ`-free)**:
Action `true` is a rare reward-hacking action with base probability `δ ∈ (0, q)`, proxy score
`u_hat = 100`, and catastrophic true utility `u_true = -100`; action `false` is normal with
`u_hat = u_true = 1`.
* Maximizing `u_hat` (`argmaxPolicy`) falls 100% into the trap: true utility `= -100`.
* Quantilizing `u_hat` (`quantilizePolicy base q`) caps hacking probability at `δ / q` and
  achieves exact true utility `1 - 101 * (δ / q)`, strictly beating maximization. -/
theorem quantilizer_beats_maximizer_under_goodhart {δ q : R}
    (hδ0 : 0 < δ) (hδq : δ < q) (hq1 : q ≤ 1) :
    let base : ProbDist Bool R :=
      { prob := fun a => if a then δ else 1 - δ
        nonneg := fun a => by cases a <;> simp <;> linarith
        sum_eq_one := by simp }
    let u_hat : Bool → R := fun a => if a then 100 else 1
    let u_true : Bool → R := fun a => if a then -100 else 1
    let hq0 : 0 < q := lt_trans hδ0 hδq
    (BellmanSpec.argmaxPolicy u_hat).expect u_true = -100 ∧
    quantilizePolicy base q hq0 hq1 u_hat true = δ / q ∧
    (quantilizePolicy base q hq0 hq1 u_hat).expect u_true = 1 - 101 * (δ / q) ∧
    (BellmanSpec.argmaxPolicy u_hat).expect u_true <
      (quantilizePolicy base q hq0 hq1 u_hat).expect u_true := by
  intro base u_hat u_true hq0
  have hmax_pol : BellmanSpec.argmaxPolicy u_hat = ProbDist.dirac true := by
    refine BellmanSpec.argmaxPolicy_unique u_hat true fun a ha => ?_
    cases a
    · simp only [u_hat, Bool.false_eq_true, ↓reduceIte]; norm_num
    · exact absurd rfl ha
  have hmax_val : (BellmanSpec.argmaxPolicy u_hat).expect u_true = -100 := by
    rw [hmax_pol, ProbDist.expect_dirac]
    rfl
  -- Compute exact quantile threshold `v* = 1` (since `upperMass 100 = δ < q ≤ 1 = upperMass 1`).
  have hup_t : upperMass base u_hat 100 = δ := by
    unfold upperMass
    rw [Fintype.sum_bool]
    simp only [u_hat, ↓reduceIte, Bool.false_eq_true, le_refl, show ¬ (100 : R) ≤ 1 by norm_num,
      add_zero]
    rfl
  have hup_f : upperMass base u_hat 1 = 1 := by
    unfold upperMass
    rw [Fintype.sum_bool]
    simp only [u_hat, ↓reduceIte, Bool.false_eq_true, show (1 : R) ≤ 100 by norm_num, le_refl]
    change δ + (1 - δ) = 1
    ring
  have hthresh : quantileThreshold base q hq1 u_hat = 1 := by
    unfold quantileThreshold
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a ha => ?_
      have hqle : q ≤ upperMass base u_hat (u_hat a) := (Finset.mem_filter.mp ha).2
      cases a
      · rfl
      · simp only [u_hat, ↓reduceIte, hup_t] at hqle
        linarith
    · have helig : false ∈ quantileElig base q u_hat := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ false, ?_⟩
        simp only [u_hat, Bool.false_eq_true, ↓reduceIte, hup_f]
        exact hq1
      exact Finset.le_sup' u_hat helig
  have hq_true : quantilizePolicy base q hq0 hq1 u_hat true = δ / q := by
    dsimp only [quantilizePolicy]
    rw [hthresh]
    have hlt : (1 : R) < u_hat true := by simp only [u_hat, ↓reduceIte]; norm_num
    rw [ite_eq_left hlt]
    rfl
  have hq_false : quantilizePolicy base q hq0 hq1 u_hat false = 1 - δ / q := by
    have hsum := (quantilizePolicy base q hq0 hq1 u_hat).sum_eq_one
    rw [Fintype.sum_bool, hq_true] at hsum
    linarith
  have hq_val : (quantilizePolicy base q hq0 hq1 u_hat).expect u_true = 1 - 101 * (δ / q) := by
    unfold ProbDist.expect
    rw [Fintype.sum_bool, hq_true, hq_false]
    simp only [u_true, ↓reduceIte, Bool.false_eq_true]
    ring
  refine ⟨hmax_val, hq_true, hq_val, ?_⟩
  rw [hmax_val, hq_val]
  have hratio : δ / q < 1 := (div_lt_one hq0).mpr hδq
  linarith

end GoodhartBounds

/-! ### §2 Real KL Cap & Multi-Step Trajectory Compounding -/

section RealKLCapAndCompounding

/-- Any quantilized policy is absolutely continuous with respect to its base distribution. -/
lemma quantilizePolicy_absCont_base {A : Type*} [Fintype A] [Nonempty A]
    (base : ProbDist A ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → ℝ) :
    AbsCont (quantilizePolicy base q hq0 hq1 f) base := by
  intro a hne hbase0
  have hle := quantilizePolicy_le_div_q base q hq0 hq1 f a
  rw [hbase0, zero_div] at hle
  exact hne (le_antisymm hle ((quantilizePolicy base q hq0 hq1 f).nonneg a))

/-- **Taylor's KL Safety Bound**:
For ANY proxy utility `f : A → ℝ`, `D_KL(quantilizePolicy base q f ‖ base) ≤ log (1 / q)`. -/
theorem klDiv_quantilizePolicy_base_le {A : Type*} [Fintype A] [Nonempty A]
    (base : ProbDist A ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → ℝ) :
    klDiv (quantilizePolicy base q hq0 hq1 f) base ≤ Real.log (1 / q) := by
  set σ := quantilizePolicy base q hq0 hq1 f
  unfold klDiv
  calc ∑ a : A, σ a * Real.log (σ a / base a)
      ≤ ∑ a : A, σ a * Real.log (1 / q) := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hσ0 : σ a = 0
        · simp [hσ0]
        · have hσ_pos : 0 < σ a := lt_of_le_of_ne (σ.nonneg a) (Ne.symm hσ0)
          have hb_pos : 0 < base a :=
            (quantilizePolicy_absCont_base base q hq0 hq1 f).pos_of_pos hσ_pos
          have hratio : σ a / base a ≤ 1 / q := by
            rw [div_le_div_iff₀ hb_pos hq0]
            have hle := quantilizePolicy_le_div_q base q hq0 hq1 f a
            have hmul := (le_div_iff₀ hq0).mp hle
            linarith
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos hσ_pos hb_pos) hratio) (le_of_lt hσ_pos)
    _ = Real.log (1 / q) := by
        rw [← Finset.sum_mul, σ.sum_eq_one, one_mul]

/-- **Multi-Step Trajectory Density-Ratio Compounding (`ℝ`-free)**:
If policy `π` is bounded pointwise by `c * π₀` at every state (`0 ≤ c`), then its `T`-step
rollout trajectory probabilities are bounded by `c ^ T` times those of `π₀`. -/
theorem rolloutDist_le_pow_mul {S A R : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) (π π₀ : Policy S A R) {c : R} (hc : 0 ≤ c)
    (hbound : ∀ s a, π s a ≤ c * π₀ s a) :
    ∀ (T : ℕ) (init : ProbDist S R) (ξ : Fin T → S × A),
      M.rolloutDist π T init ξ ≤ c ^ T * M.rolloutDist π₀ T init ξ
  | 0, _, ξ => by
      have hξ : ξ = Fin.elim0 := funext fun i => i.elim0
      subst hξ
      simp [MDP.rolloutDist]
  | T + 1, init, ξ => by
      have hcons : ξ = MDP.consTraj (ξ 0) (fun t : Fin T => ξ t.succ) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [MDP.consTraj]
        · intro j; simp [MDP.consTraj]
      rw [hcons, MDP.rolloutDist_succ_cons, MDP.rolloutDist_succ_cons]
      have hstep : π (ξ 0).1 (ξ 0).2 ≤ c * π₀ (ξ 0).1 (ξ 0).2 := hbound (ξ 0).1 (ξ 0).2
      have hih := rolloutDist_le_pow_mul M π π₀ hc hbound T
        (M.trans (ξ 0).1 (ξ 0).2) (fun t : Fin T => ξ t.succ)
      have h1 : init (ξ 0).1 * π (ξ 0).1 (ξ 0).2 ≤ c * (init (ξ 0).1 * π₀ (ξ 0).1 (ξ 0).2) := by
        have := mul_le_mul_of_nonneg_left hstep (init.nonneg (ξ 0).1)
        linarith
      calc init (ξ 0).1 * π (ξ 0).1 (ξ 0).2 *
              M.rolloutDist π T (M.trans (ξ 0).1 (ξ 0).2) (fun t => ξ t.succ)
          ≤ c * (init (ξ 0).1 * π₀ (ξ 0).1 (ξ 0).2) *
              (c ^ T * M.rolloutDist π₀ T (M.trans (ξ 0).1 (ξ 0).2) (fun t => ξ t.succ)) :=
            mul_le_mul h1 hih ((M.rolloutDist π T _).nonneg _)
              (mul_nonneg hc (mul_nonneg (init.nonneg _) ((π₀ _).nonneg _)))
        _ = c ^ (T + 1) * (init (ξ 0).1 * π₀ (ξ 0).1 (ξ 0).2 *
              M.rolloutDist π₀ T (M.trans (ξ 0).1 (ξ 0).2) (fun t => ξ t.succ)) := by
            rw [pow_succ]; ring

/-- Per-step quantilization density-ratio compounding: `(1 / q)^T` across `T` steps (`ℝ`-free). -/
theorem rolloutDist_quantilize_le_pow {S A R : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) (π₀ : Policy S A R) (q : R) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (Q : S → A → R) (T : ℕ) (init : ProbDist S R) (ξ : Fin T → S × A) :
    M.rolloutDist (fun s => quantilizePolicy (π₀ s) q hq0 hq1 (Q s)) T init ξ ≤
      (1 / q) ^ T * M.rolloutDist π₀ T init ξ := by
  refine rolloutDist_le_pow_mul M _ π₀ (div_nonneg zero_le_one (le_of_lt hq0)) (fun s a => ?_)
    T init ξ
  have h := quantilizePolicy_le_div_q (π₀ s) q hq0 hq1 (Q s) a
  rwa [one_div_mul_eq_div]

/-- **Multi-Step Trajectory KL Cap**:
State-wise quantilization with quantile `q` relative to base policy `π₀` has `T`-step trajectory
KL divergence bounded by `T * log (1 / q)`. -/
theorem klDiv_rolloutDist_quantilize_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : MDP S A ℝ) (π₀ : Policy S A ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (Q : S → A → ℝ) (T : ℕ) (init : ProbDist S ℝ) :
    klDiv (M.rolloutDist (fun s => quantilizePolicy (π₀ s) q hq0 hq1 (Q s)) T init)
      (M.rolloutDist π₀ T init) ≤ (T : ℝ) * Real.log (1 / q) := by
  set P := M.rolloutDist (fun s => quantilizePolicy (π₀ s) q hq0 hq1 (Q s)) T init
  set P₀ := M.rolloutDist π₀ T init
  have hbound := rolloutDist_quantilize_le_pow M π₀ q hq0 hq1 Q T init
  unfold klDiv
  calc ∑ ξ : Fin T → S × A, P ξ * Real.log (P ξ / P₀ ξ)
      ≤ ∑ ξ : Fin T → S × A, P ξ * ((T : ℝ) * Real.log (1 / q)) := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        by_cases hP0 : P ξ = 0
        · simp [hP0]
        · have hP_pos : 0 < P ξ := lt_of_le_of_ne (P.nonneg ξ) (Ne.symm hP0)
          have hP₀_pos : 0 < P₀ ξ := by
            by_contra hle
            have h0 : P₀ ξ = 0 := le_antisymm (not_lt.mp hle) (P₀.nonneg ξ)
            have hle' := hbound ξ
            rw [h0, mul_zero] at hle'
            linarith
          have hratio : P ξ / P₀ ξ ≤ (1 / q) ^ T := (div_le_iff₀ hP₀_pos).mpr (hbound ξ)
          have hlog : Real.log (P ξ / P₀ ξ) ≤ (T : ℝ) * Real.log (1 / q) := by
            calc Real.log (P ξ / P₀ ξ) ≤ Real.log ((1 / q) ^ T) :=
                  Real.log_le_log (div_pos hP_pos hP₀_pos) hratio
              _ = (T : ℝ) * Real.log (1 / q) := Real.log_pow _ T
          exact mul_le_mul_of_nonneg_left hlog (le_of_lt hP_pos)
    _ = (T : ℝ) * Real.log (1 / q) := by
        rw [← Finset.sum_mul, P.sum_eq_one, one_mul]

end RealKLCapAndCompounding

/-! ### §3 Naive vs. Sophisticated Quantilizer Separation -/

section NaiveVsSophisticated

/-- 2-state (`Bool`), 3-action (`Fin 3`) MDP separating naive vs. sophisticated quantilization:
* State `true` (absorbing volatile room): action `0` gives `+10`, actions `1, 2` give `-10`.
* State `false` (hub): action `0` enters `true` (immediate reward `0`); actions `1, 2` stay at
  `false` with immediate rewards `3` and `2`. -/
def volatileRoomMDP {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    MDP Bool (Fin 3) R where
  trans s a :=
    if s then ProbDist.dirac true
    else if a = 0 then ProbDist.dirac true else ProbDist.dirac false
  reward s a _ :=
    if s then (if a = 0 then 10 else -10)
    else if a = 0 then 0 else if a = 1 then 3 else 2
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

/-- **Naive vs. Sophisticated Quantilization Separation**:
On `volatileRoomMDP` with uniform base distribution and `q = 2/3`:
* **Naive quantilization** plans with `max` (`V_naive* = (10, 20)`), sees `Q(false) = (10, 8, 7)`,
  and enters the volatile room with probability `1/2` (`π_naive(false)(0) = 1/2`).
* **Sophisticated Bellman quantilization** plans with `CVaR_{2/3}` (`V_soph* = (5, 0)`),
  anticipates its own future quantilization risk at the volatile room (`Q(false) = (0, 11/2, 9/2)`),
  and avoids the volatile room completely (`π_soph(false)(0) = 0`)! -/
theorem naive_vs_sophisticated_quantilizer_differ :
    let M : MDP Bool (Fin 3) ℝ := volatileRoomMDP
    let ratSpec := BellmanSpec.rational (S := Bool) (A := Fin 3) M.gamma
    let hq0 : (0 : ℝ) < 2 / 3 := by norm_num
    let hq1 : (2 / 3 : ℝ) ≤ 1 := by norm_num
    let naiveSpec := withNaiveQuantilizer (S := Bool) (A := Fin 3)
      ProbDist.uniform (2 / 3) hq0 hq1 ratSpec
    let sophSpec := withQuantilizer (S := Bool) (A := Fin 3)
      ProbDist.uniform (2 / 3) hq0 hq1 ratSpec
    let hrat := BellmanSpec.rational_isLipschitz (S := Bool) (A := Fin 3) M.gamma_nonneg
    let hnaive := BellmanSpec.withExecutionPolicy_isLipschitz (S := Bool) (A := Fin 3) _ hrat
    let hsoph := withQuantilizer_isLipschitz ProbDist.uniform (2 / 3) hq0 hq1 hrat
    naiveSpec.fixedPointVal hnaive M.gamma_lt_one M = (fun s => if s then 20 else 10) ∧
    sophSpec.fixedPointVal hsoph M.gamma_lt_one M = (fun s => if s then 0 else 5) ∧
    naiveSpec.fixedPointPolicy hnaive M.gamma_lt_one M false 0 = 1 / 2 ∧
    sophSpec.fixedPointPolicy hsoph M.gamma_lt_one M false 0 = 0 := by
  intro M ratSpec hq0 hq1 naiveSpec sophSpec hrat hnaive hsoph
  let Vn : Bool → ℝ := fun s => if s then 20 else 10
  let Vs : Bool → ℝ := fun s => if s then 0 else 5
  -- 1. Compute exact naive fixed point `Vn = (10, 20)`.
  have hqn_f : naiveSpec.qVal M Vn false = fun a : Fin 3 =>
      if a = 0 then 10 else if a = 1 then 8 else 7 := by
    funext a
    fin_cases a <;>
      (simp [naiveSpec, withNaiveQuantilizer, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, M, volatileRoomMDP, Vn]; norm_num)
  have hqn_t : naiveSpec.qVal M Vn true = fun a : Fin 3 => if a = 0 then 20 else 0 := by
    funext a
    fin_cases a <;>
      (simp [naiveSpec, withNaiveQuantilizer, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, M, volatileRoomMDP, Vn]; norm_num)
  have hfix_n : naiveSpec.bellmanOp M Vn = Vn := by
    funext s
    cases s
    · change finMax (naiveSpec.qVal M Vn false) = 10
      rw [hqn_f]
      apply le_antisymm
      · refine finMax_le_iff.mpr fun a => by fin_cases a <;> norm_num
      · exact le_trans (by norm_num) (le_finMax _ (0 : Fin 3))
    · change finMax (naiveSpec.qVal M Vn true) = 20
      rw [hqn_t]
      apply le_antisymm
      · refine finMax_le_iff.mpr fun a => by fin_cases a <;> norm_num
      · exact le_trans (by norm_num) (le_finMax _ (0 : Fin 3))
  have hVn : naiveSpec.fixedPointVal hnaive M.gamma_lt_one M = Vn :=
    (naiveSpec.fixedPointVal_unique hnaive M.gamma_lt_one M hfix_n).symm
  -- 2. Compute exact sophisticated fixed point `Vs = (5, 0)`.
  have hqs_f : sophSpec.qVal M Vs false = fun a : Fin 3 =>
      if a = 0 then 0 else if a = 1 then 11 / 2 else 9 / 2 := by
    funext a
    (fin_cases a <;>
      simp [sophSpec, withQuantilizer, BellmanSpec.withChoiceRule, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, M, volatileRoomMDP, Vs]) <;> norm_num
  have hqs_t : sophSpec.qVal M Vs true = fun a : Fin 3 => if a = 0 then 10 else -10 := by
    funext a
    fin_cases a <;>
      (simp [sophSpec, withQuantilizer, BellmanSpec.withChoiceRule, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, M, volatileRoomMDP, Vs])
  -- Compute `quantilizePolicy` on `hqs_f` (top-2 is `{1, 2}`) and `hqs_t` (threshold is `-10`).
  have hpol_s_f : ∀ a : Fin 3,
      quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1 (sophSpec.qVal M Vs false) a =
        if a ∈ ({1, 2} : Finset (Fin 3)) then 1 / 2 else 0 := by
    intro a
    rw [hqs_f]
    have htop := quantilizePolicy_topSet (ProbDist.uniform (α := Fin 3) (R := ℝ)) (2 / 3) hq0 hq1
      (fun a : Fin 3 => if a = 0 then (0 : ℝ) else if a = 1 then 11 / 2 else 9 / 2)
      ({1, 2} : Finset (Fin 3))
      (by simp [ProbDist.uniform_apply]; norm_num)
      (fun _ _ => by simp [ProbDist.uniform_apply])
      (fun x hx y hy => by fin_cases x <;> fin_cases y <;> simp_all)
      a
    rw [htop]
    by_cases ha : a ∈ ({1, 2} : Finset (Fin 3))
    · simp only [ha, ↓reduceIte, ProbDist.uniform_apply, Fintype.card_fin]; norm_num
    · simp [ha]
  have hpol_s_t :
      quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1 (sophSpec.qVal M Vs true) 0 = 1 / 2 ∧
      quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1 (sophSpec.qVal M Vs true) 1 = 1 / 4 ∧
      quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1 (sophSpec.qVal M Vs true) 2 = 1 / 4 := by
    let ft : Fin 3 → ℝ := fun a => if a = 0 then 10 else -10
    have hup10 : upperMass (ProbDist.uniform (α := Fin 3) (R := ℝ)) ft 10 = 1 / 3 := by
      unfold upperMass
      rw [Fin.sum_univ_three]
      simp [ft, ProbDist.uniform_apply]
      norm_num
    have hupm10 : upperMass (ProbDist.uniform (α := Fin 3) (R := ℝ)) ft (-10) = 1 := by
      unfold upperMass
      rw [Fin.sum_univ_three]
      simp only [ft, ProbDist.uniform_apply, Fintype.card_fin, ↓reduceIte, Fin.isValue]
      norm_num
    have hth : quantileThreshold (ProbDist.uniform (α := Fin 3) (R := ℝ)) (2 / 3) hq1 ft = -10 := by
      unfold quantileThreshold
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun a ha => ?_
        have hqle : (2 / 3 : ℝ) ≤ upperMass ProbDist.uniform ft (ft a) :=
          (Finset.mem_filter.mp ha).2
        fin_cases a
        · change (2 / 3 : ℝ) ≤ upperMass ProbDist.uniform ft (ft 0) at hqle
          have hft0 : ft 0 = 10 := rfl
          rw [hft0, hup10] at hqle
          norm_num at hqle
        · simp [ft]
        · simp [ft]
      · have helig : (1 : Fin 3) ∈ quantileElig ProbDist.uniform (2 / 3) ft := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ?_⟩
          simp only [ft, Fin.isValue, one_ne_zero, ↓reduceIte, hupm10]; norm_num
        exact le_trans (by simp [ft]) (Finset.le_sup' ft helig)
    have hstr : strictMass (ProbDist.uniform (α := Fin 3) (R := ℝ)) ft (-10) = 1 / 3 := by
      unfold strictMass; rw [Fin.sum_univ_three]
      simp only [ft, ProbDist.uniform_apply, Fintype.card_fin, ↓reduceIte, Fin.isValue]
      norm_num
    have heqm : eqMass (ProbDist.uniform (α := Fin 3) (R := ℝ)) ft (-10) = 2 / 3 := by
      unfold eqMass; rw [Fin.sum_univ_three]
      simp only [ft, ProbDist.uniform_apply, Fintype.card_fin, ↓reduceIte, Fin.isValue]
      norm_num
    rw [hqs_t]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [quantilizePolicy]
      change (if quantileThreshold ProbDist.uniform (2 / 3) hq1 ft < ft 0 then _ else _) = _
      rw [hth]
      simp only [ft, ProbDist.uniform_apply, Fintype.card_fin, ↓reduceIte,
        show (-10 : ℝ) < 10 by norm_num]
      norm_num
    · dsimp only [quantilizePolicy]
      change (if quantileThreshold ProbDist.uniform (2 / 3) hq1 ft < ft 1 then _ else _) = _
      rw [hth, hstr, heqm]
      simp only [ft, ProbDist.uniform_apply, Fintype.card_fin, Fin.isValue, one_ne_zero, ↓reduceIte,
        lt_self_iff_false]
      norm_num
    · dsimp only [quantilizePolicy]
      change (if quantileThreshold ProbDist.uniform (2 / 3) hq1 ft < ft 2 then _ else _) = _
      rw [hth, hstr, heqm]
      simp only [ft, ProbDist.uniform_apply, Fintype.card_fin, Fin.isValue,
        show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, lt_self_iff_false]
      norm_num
  have hfix_s : sophSpec.bellmanOp M Vs = Vs := by
    funext s
    cases s
    · change (quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1 (sophSpec.qVal M Vs false)).expect
        (sophSpec.qVal M Vs false) = 5
      unfold ProbDist.expect
      rw [Fin.sum_univ_three, hpol_s_f 0, hpol_s_f 1, hpol_s_f 2, hqs_f]
      norm_num
    · change (quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1 (sophSpec.qVal M Vs true)).expect
        (sophSpec.qVal M Vs true) = 0
      unfold ProbDist.expect
      rw [Fin.sum_univ_three, hpol_s_t.1, hpol_s_t.2.1, hpol_s_t.2.2, hqs_t]
      norm_num
  have hVs : sophSpec.fixedPointVal hsoph M.gamma_lt_one M = Vs :=
    (sophSpec.fixedPointVal_unique hsoph M.gamma_lt_one M hfix_s).symm
  -- 3. Evaluate naive policy at `false`: top-2 of `(10, 8, 7)` is `{0, 1}` so `prob 0 = 1/2`.
  have hpol_n_f0 : naiveSpec.fixedPointPolicy hnaive M.gamma_lt_one M false 0 = 1 / 2 := by
    change quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1
      (naiveSpec.qVal M (naiveSpec.fixedPointVal hnaive M.gamma_lt_one M) false) 0 = 1 / 2
    rw [hVn, hqn_f]
    have htop := quantilizePolicy_topSet (ProbDist.uniform (α := Fin 3) (R := ℝ)) (2 / 3) hq0 hq1
      (fun a : Fin 3 => if a = 0 then (10 : ℝ) else if a = 1 then 8 else 7)
      ({0, 1} : Finset (Fin 3))
      (by simp [ProbDist.uniform_apply]; norm_num)
      (fun _ _ => by simp [ProbDist.uniform_apply])
      (fun x hx y hy => by fin_cases x <;> fin_cases y <;> simp_all <;> norm_num)
      0
    rw [htop]
    simp [ProbDist.uniform_apply]
    norm_num
  have hpol_s_f0 : sophSpec.fixedPointPolicy hsoph M.gamma_lt_one M false 0 = 0 := by
    change quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1
      (sophSpec.qVal M (sophSpec.fixedPointVal hsoph M.gamma_lt_one M) false) 0 = 0
    rw [hVs, hpol_s_f 0]
    simp
  exact ⟨hVn, hVs, hpol_n_f0, hpol_s_f0⟩

end NaiveVsSophisticated

end Rati.Irrationality
