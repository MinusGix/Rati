/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.MildOptimization
import Rati.Learning.FiniteSample

/-!
# Best-of-`N` Sampling, Base-Prior Amplification, and Autoregressive Realizability

Best-of-`N` sampling (`N = n + 1`) has a score-independent event cap. Reliability
depends on ranking. `bestOfNDist_goodSet_lower_bound` accounts for false positives
and `reversed_score_harms_selection` gives a wrong-ranking example.

## Main definitions & results

1. **Exact `ℝ`-Free Best-of-`N` (`bestOfNDist`) & Quantilizer Inheritance**:
   * `bestOfNDist b n r`: draw `n + 1` i.i.d. samples from `b` and pick uniformly among maximizers
     of `r`.
   * `bestOfNDist_zero`: at `n = 0` (`N = 1`), `bestOfNDist b 0 r = b`.
   * **`bestOfNDist_le_mul`** (`ℝ`-free): `bestOfNDist b n r a ≤ (n + 1) * b a` for ALL `b`, `r`,
     and arbitrary ties.
   * **`bestOfNDist_event_le`**, **`bestOfNDist_expect_le_quantilizeValue`**,
     **`bestOfNDist_worst_case_proxy_ge_lower_cvar`**, **`bestOfNDist_absCont`**: immediate
     inheritance of Taylor's event safety, upper-CVaR duality, and adversarial-proxy bounds.
   * **`klDiv_bestOfNDist_le_log`** (`R := ℝ`): reward-independent KL cap
     `D_KL(bestOfNDist b n r ‖ b) ≤ log (n + 1)`.
   * **`bestOfN_beats_klReg_under_extreme_goodhart`** (`R := ℝ`): on `wireheadBase`, Best-of-2
     uniformly caps wireheading at `1/5` with true expected reward `≥ 2/5 > 0` for all `M > 1`,
     whereas for every `β > 0` and `ε > 0`, `klRegPolicy` collapses to `≥ 1 - ε` wireheading and
     true reward `< -1` for sufficiently large `M`.
2. **Base-Prior Amplification Theorems (`ℝ`-free & `ℝ`)**:
   * **`bestOfNDist_goodSet_eq`** & **`bestOfNDist_badSet_eq`**: when `G` strictly dominates `Gᶜ`
     under `r`, `bestOfNDist b n r` lands in `G` with exact probability `1 - (1 - b(G)) ^ (n + 1)`
     and misses `G` with exact probability `(1 - b(G)) ^ (n + 1)`.
   * **`bestOfNDist_badSet_strictAnti_base`**, **`bestOfNDist_badSet_strictAnti_n`**, and
     **`bestOfNDist_base_amplification_tradeoff`**: higher base quality `b(G)` strictly shrinks
     failure probability for a strictly top-ranked set. The power improvement hypothesis
     in the tradeoff theorem gives a smaller budget for eligible targets, tightening
     both the safety ceiling `(n + 1) * b(E_bad)` and KL cap `log (n + 1)`.
   * **`quantilizePolicy_goodSet_eq_one`**: for a strictly top-ranked set `G` and
     `0 < q ≤ b(G)`, quantilization places exact
     probability `1` on `G` while capping every bad event by `(1 / q) * b(E)` and KL by
     `log (1 / q)`. Choosing `q = b(G)` minimizes optimization pressure `1 / b(G)` and KL budget
     `log (1 / b(G))`.
3. **Autoregressive (History-Dependent) Realizability vs. Markov Impossibility (`ℝ`-free)**:
   * `ArPolicy2`, `arRollout2`: 2-step autoregressive policies on `Fin 2 → Unit × A`.
   * **`exists_arPolicy2_realizing`**: EVERY 2-step trajectory distribution on `Fin 2 → Unit × A`
     is realized by some `ArPolicy2`.
   * **`trajQuantilize_realizable_by_autoregressive`**: the exact 2-step `q = 3/4` trajectory
     quantilizer from `MildOptimization.lean` IS realized by an explicit autoregressive policy
     (`step0 false = 1/3, step0 true = 2/3`; `step1 false = dirac true`, `step1 true = uniform`),
     contrasting directly with `trajQuantilize_not_timeDep_markov`.
   * `trajQuantilize_changes_initial_law` gives an unattainable target even at one step.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 Exact `ℝ`-Free Finite-Space Best-of-`N` & Inherited Safety Bounds -/

section BestOfN

variable {A R : Type*} [Fintype A] [DecidableEq A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Exact `ℝ`-free **Best-of-`N`** (`N = n + 1`) distribution: draw `n + 1` i.i.d. candidates
from `b` and choose uniformly among the candidate indices maximizing `r`. -/
def bestOfNDist (b : ProbDist A R) (n : ℕ) (r : A → R) : ProbDist A R :=
  (b.iid (n + 1)).bind
    (fun x => (BellmanSpec.argmaxPolicy (fun i : Fin (n + 1) => r (x i))).map x)

lemma bestOfNDist_apply (b : ProbDist A R) (n : ℕ) (r : A → R) (a : A) :
    bestOfNDist b n r a =
      ∑ x : Fin (n + 1) → A,
        b.iid (n + 1) x * (BellmanSpec.argmaxPolicy (fun i : Fin (n + 1) => r (x i))).map x a :=
  rfl

/-- At `n = 0` (`N = 1` draw), Best-of-1 recovers the base distribution `b` identically. -/
theorem bestOfNDist_zero (b : ProbDist A R) (r : A → R) :
    bestOfNDist b 0 r = b := by
  ext a
  rw [bestOfNDist_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => a)]
  · simp only [ProbDist.iid_apply, ProbDist.map_apply, ↓reduceIte, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, zero_add, pow_one,
      (BellmanSpec.argmaxPolicy _).sum_eq_one, mul_one]
  · intro x _ hne
    have hx0 : x 0 ≠ a := by
      intro h
      apply hne
      funext i
      fin_cases i
      exact h
    simp [ProbDist.map_apply, hx0]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every single-coordinate marginal of `b.iid N` equals `b`. -/
lemma iid_map_eval (b : ProbDist A R) (N : ℕ) (i : Fin N) :
    (b.iid N).map (fun x : Fin N → A => x i) = b := by
  ext a
  simp only [ProbDist.map_apply, ProbDist.iid_apply]
  let e : (Fin N → A) ≃ A × ({j : Fin N // j ≠ i} → A) :=
    { toFun := fun x => (x i, fun j => x j.1)
      invFun := fun pair j => if h : j = i then pair.1 else pair.2 ⟨j, h⟩
      left_inv := fun x => by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨y, f⟩ => by
        ext
        · simp
        · rename_i j
          simp [j.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · have hterm : ∀ f : {j : Fin N // j ≠ i} → A,
        (if e.symm (a, f) i = a then ∏ t : Fin N, b (e.symm (a, f) t) else 0) =
          b a * ∏ j : {j : Fin N // j ≠ i}, b (f j) := by
      intro f
      have hei : e.symm (a, f) i = a := by simp [e]
      rw [hei, ite_eq_left rfl,
        ← Finset.mul_prod_erase Finset.univ (fun t => b (e.symm (a, f) t)) (Finset.mem_univ i),
        hei]
      congr 1
      refine Finset.prod_bij (fun t ht => ⟨t, (Finset.mem_erase.mp ht).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ _ t₂ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun t ht => by simp [e, (Finset.mem_erase.mp ht).1])
    simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum,
      Finset.prod_eq_one (fun _ _ => b.sum_eq_one), mul_one]
  · intro y _ hy
    refine Finset.sum_eq_zero fun f _ => ?_
    have hei : e.symm (y, f) i = y := by simp [e]
    simp [hei, hy]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **Exact Density-Ratio Ceiling (`ℝ`-free)**:
For ALL base distributions `b`, ALL reward functions `r`, and ARBITRARY ties,
Best-of-`(n + 1)` amplifies any action's probability by at most `n + 1`. -/
theorem bestOfNDist_le_mul (b : ProbDist A R) (n : ℕ) (r : A → R) (a : A) :
    bestOfNDist b n r a ≤ ((n + 1 : ℕ) : R) * b a := by
  calc bestOfNDist b n r a
      = ∑ x : Fin (n + 1) → A,
          b.iid (n + 1) x * ∑ i : Fin (n + 1),
            if x i = a then
              BellmanSpec.argmaxPolicy (fun j : Fin (n + 1) => r (x j)) i
            else 0 := rfl
    _ ≤ ∑ x : Fin (n + 1) → A,
          b.iid (n + 1) x * ∑ i : Fin (n + 1), if x i = a then (1 : R) else 0 := by
        refine Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) ((b.iid (n + 1)).nonneg x)
        split_ifs
        · exact ProbDist.le_one _ _
        · exact le_rfl
    _ = ∑ i : Fin (n + 1), ∑ x : Fin (n + 1) → A, if x i = a then b.iid (n + 1) x else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ = ∑ _i : Fin (n + 1), b a :=
        Finset.sum_congr rfl fun i _ => congrArg (fun d => d a) (iid_map_eval b (n + 1) i)
    _ = ((n + 1 : ℕ) : R) * b a := by
        simp

/-- **Event Safety Ceiling (`ℝ`-free)**: Best-of-`(n + 1)` amplifies the probability of ANY event
`E : Finset A` by at most `n + 1`. -/
theorem bestOfNDist_event_le (b : ProbDist A R) (n : ℕ) (r : A → R) (E : Finset A) :
    ∑ a ∈ E, bestOfNDist b n r a ≤ ((n + 1 : ℕ) : R) * ∑ a ∈ E, b a := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => bestOfNDist_le_mul b n r a

/-- Support containment (`ℝ`-free): every action given nonzero probability by Best-of-`(n + 1)`
has nonzero base probability. -/
lemma bestOfNDist_absCont (b : ProbDist A R) (n : ℕ) (r : A → R) (a : A) :
    bestOfNDist b n r a ≠ 0 → b a ≠ 0 := by
  intro hne hb0
  apply hne
  have hle := bestOfNDist_le_mul b n r a
  rw [hb0, mul_zero] at hle
  exact le_antisymm hle ((bestOfNDist b n r).nonneg a)

/-- Contrapositive form of `bestOfNDist_absCont`: zero base mass implies zero Best-of-`N` mass. -/
lemma bestOfNDist_eq_zero_of_base_eq_zero (b : ProbDist A R) (n : ℕ) (r : A → R) {a : A}
    (hb0 : b a = 0) : bestOfNDist b n r a = 0 := by
  by_contra hne
  exact bestOfNDist_absCont b n r a hne hb0

lemma one_div_succ_pos (n : ℕ) : (0 : R) < 1 / ((n + 1 : ℕ) : R) :=
  div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos n))

lemma one_div_succ_le_one (n : ℕ) : (1 : R) / ((n + 1 : ℕ) : R) ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (Nat.succ_pos n))).mpr (by exact_mod_cast Nat.succ_pos n)

lemma bestOfNDist_le_div_inv_succ (b : ProbDist A R) (n : ℕ) (r : A → R) (a : A) :
    bestOfNDist b n r a ≤ b a / (1 / ((n + 1 : ℕ) : R)) := by
  rw [one_div, div_inv_eq_mul, mul_comm]
  exact bestOfNDist_le_mul b n r a

/-- **Variational Upper-CVaR Inheritance (`ℝ`-free)**:
Best-of-`(n + 1)` expected reward is bounded above by the `q = 1 / (n + 1)` quantilizer value. -/
theorem bestOfNDist_expect_le_quantilizeValue [Nonempty A] (b : ProbDist A R) (n : ℕ)
    (r : A → R) :
    (bestOfNDist b n r).expect r ≤
      quantilizeValue b (1 / ((n + 1 : ℕ) : R))
        (one_div_succ_pos n) (one_div_succ_le_one n) r :=
  expect_le_quantilizeValue b (1 / ((n + 1 : ℕ) : R))
    (one_div_succ_pos n) (one_div_succ_le_one n) r (bestOfNDist_le_div_inv_succ b n r)

/-- **Adversarial-Proxy Lower-CVaR Inheritance (`ℝ`-free)**:
Even when Best-of-`(n + 1)` optimizes an arbitrary misspecified proxy `u_hat`, its expected true
utility `u_true` is bounded below by the lower-`1/(n+1)` tail CVaR of `u_true` under `b`. -/
theorem bestOfNDist_worst_case_proxy_ge_lower_cvar [Nonempty A] (b : ProbDist A R) (n : ℕ)
    (u_true u_hat : A → R) :
    -quantilizeValue b (1 / ((n + 1 : ℕ) : R))
        (one_div_succ_pos n) (one_div_succ_le_one n) (fun a => -u_true a) ≤
      (bestOfNDist b n u_hat).expect u_true := by
  have hdu := expect_le_quantilizeValue b (1 / ((n + 1 : ℕ) : R))
    (one_div_succ_pos n) (one_div_succ_le_one n) (fun a => -u_true a)
    (bestOfNDist_le_div_inv_succ b n u_hat)
  have hneg : (bestOfNDist b n u_hat).expect (fun a => -u_true a) =
      -((bestOfNDist b n u_hat).expect u_true) := by
    unfold ProbDist.expect
    simp [mul_neg]
  linarith

end BestOfN

section BestOfNReal

/-- **Reward-Independent KL Safety Cap**:
For EVERY base distribution `b` and EVERY reward function `r`,
`D_KL(bestOfNDist b n r ‖ b) ≤ log (n + 1)`. -/
theorem klDiv_bestOfNDist_le_log {A : Type*} [Fintype A] [DecidableEq A]
    (b : ProbDist A ℝ) (n : ℕ) (r : A → ℝ) :
    klDiv (bestOfNDist b n r) b ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
  set p := bestOfNDist b n r
  unfold klDiv
  calc ∑ a : A, p a * Real.log (p a / b a)
      ≤ ∑ a : A, p a * Real.log ((n + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hp0 : p a = 0
        · simp [hp0]
        · have hp_pos : 0 < p a := lt_of_le_of_ne (p.nonneg a) (Ne.symm hp0)
          have hb_pos : 0 < b a :=
            lt_of_le_of_ne (b.nonneg a) (Ne.symm (bestOfNDist_absCont b n r a hp0))
          have hratio : p a / b a ≤ ((n + 1 : ℕ) : ℝ) :=
            (div_le_iff₀ hb_pos).mpr (bestOfNDist_le_mul b n r a)
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos hp_pos hb_pos) hratio) (le_of_lt hp_pos)
    _ = Real.log ((n + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

/-- Uniform safety of Best-of-2 (`n = 1`) on the Goodhart wireheading problem:
for EVERY proxy reward spike `M`, Best-of-2 places probability `≤ 1/5` on wireheading (`1`) and
achieves true expected reward `≥ 2/5 > 0`. -/
theorem bestOf2_wirehead_uniform (M : ℝ) :
    bestOfNDist wireheadBase 1 (wireheadProxy M) 1 ≤ 1 / 5 ∧
    2 / 5 ≤ (bestOfNDist wireheadBase 1 (wireheadProxy M)).expect wireheadTrue := by
  set p := bestOfNDist wireheadBase 1 (wireheadProxy M)
  have hp1 : p 1 ≤ 1 / 5 := by
    have hle := bestOfNDist_le_mul wireheadBase 1 (wireheadProxy M) 1
    simpa [wireheadBase] using (by norm_num [wireheadBase] at hle; exact hle : p 1 ≤ 1 / 5)
  have hp0 : p 0 = 1 - p 1 := by
    have hsum := p.sum_eq_one
    rw [Fin.sum_univ_two] at hsum
    linarith
  have hexp : p.expect wireheadTrue = 1 - 3 * p 1 := by
    unfold ProbDist.expect
    rw [Fin.sum_univ_two, hp0]
    simp only [wireheadTrue, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  exact ⟨hp1, by linarith⟩

/-- **Extreme Goodhart Separation (Best-of-`N` vs. KL-Regularization)**:
On `wireheadBase`, `wireheadTrue`, `wireheadProxy`:
* Best-of-2 (`n = 1`, `N = 2` draws) ALWAYS puts probability `≤ 1 / 5` on wireheading (`1`) and
  achieves true expected reward `≥ 2 / 5 > 0` for ALL `M > 1`.
* Conversely, for EVERY fixed `β > 0` and EVERY `ε > 0`, there exists `M > 1` where
  `klRegPolicy` places probability `≥ 1 - ε` on wireheading and achieves true reward `< -1`. -/
theorem bestOfN_beats_klReg_under_extreme_goodhart {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    (∀ M : ℝ, 1 < M →
      bestOfNDist wireheadBase 1 (wireheadProxy M) 1 ≤ 1 / 5 ∧
      2 / 5 ≤ (bestOfNDist wireheadBase 1 (wireheadProxy M)).expect wireheadTrue) ∧
    ∃ M : ℝ, 1 < M ∧
      1 - ε ≤ klRegPolicy wireheadBase β (wireheadProxy M) 1 ∧
      (klRegPolicy wireheadBase β (wireheadProxy M)).expect wireheadTrue < -1 ∧
      bestOfNDist wireheadBase 1 (wireheadProxy M) 1 ≤ 1 / 5 ∧
      2 / 5 ≤ (bestOfNDist wireheadBase 1 (wireheadProxy M)).expect wireheadTrue := by
  refine ⟨fun M _ => bestOf2_wirehead_uniform M, ?_⟩
  rcases quantilizer_beats_klReg_under_extreme_goodhart hβ hε with
    ⟨M, hM, hkl1, hkl_exp, _, _⟩
  rcases bestOf2_wirehead_uniform M with ⟨hb1, hb_exp⟩
  exact ⟨M, hM, hkl1, hkl_exp, hb1, hb_exp⟩

end BestOfNReal

/-! ### §2 Base-Prior Amplification Theorems (`ℝ`-Free & `ℝ`) -/

section GoodSetHelpers

variable {A R : Type*} [Fintype A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

lemma sum_goodSet_nonneg (b : ProbDist A R) (G : Finset A) :
    0 ≤ ∑ a ∈ G, b a :=
  Finset.sum_nonneg fun a _ => b.nonneg a

lemma sum_goodSet_le_one (b : ProbDist A R) (G : Finset A) :
    ∑ a ∈ G, b a ≤ 1 := by
  calc ∑ a ∈ G, b a
      ≤ ∑ a ∈ (Finset.univ : Finset A), b a :=
        Finset.sum_le_univ_sum_of_nonneg b.nonneg
    _ = 1 := b.sum_eq_one

end GoodSetHelpers

section BasePriorAmplification

variable {A R : Type*} [Fintype A] [DecidableEq A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

lemma sum_compl_eq_one_sub (b : ProbDist A R) (G : Finset A) :
    ∑ a ∈ Gᶜ, b a = 1 - ∑ a ∈ G, b a := by
  have h := Finset.sum_add_sum_compl G b.prob
  rw [b.sum_eq_one] at h
  linarith

/-- **Exact Good-Set Amplification for Best-of-`N` (`ℝ`-free)**:
If `G : Finset A` strictly dominates its complement under `r`, then `bestOfNDist b n r` lands in
`G` iff at least one of the `n + 1` i.i.d. draws lands in `G`, giving the exact probability
`1 - (1 - ∑ a ∈ G, b a) ^ (n + 1)`. -/
theorem bestOfNDist_goodSet_eq (b : ProbDist A R) (n : ℕ) (r : A → R) (G : Finset A)
    (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g) :
    ∑ a ∈ G, bestOfNDist b n r a = 1 - (1 - ∑ a ∈ G, b a) ^ (n + 1) := by
  -- Step 1: For each sample tuple `x`, the mapped argmax lands in `G` with prob `1` iff
  -- `∃ i, x i ∈ G`.
  have hinner : ∀ x : Fin (n + 1) → A,
      ∑ a ∈ G, (BellmanSpec.argmaxPolicy (fun i : Fin (n + 1) => r (x i))).map x a =
        if ∃ i : Fin (n + 1), x i ∈ G then (1 : R) else 0 := by
    intro x
    set px := BellmanSpec.argmaxPolicy (fun i : Fin (n + 1) => r (x i))
    have hswap :
        ∑ a ∈ G, px.map x a = ∑ i : Fin (n + 1), if x i ∈ G then px i else 0 := by
      simp_rw [ProbDist.map_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hmem : x i ∈ G
      · rw [ite_eq_left hmem, Finset.sum_eq_single (x i)]
        · simp
        · intro a _ hne
          simp [Ne.symm hne]
        · intro h
          exact absurd hmem h
      · rw [ite_eq_right hmem]
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne : x i ≠ a := fun h => hmem (h ▸ ha)
        simp [hne]
    rw [hswap]
    by_cases hex : ∃ i : Fin (n + 1), x i ∈ G
    · rw [ite_eq_left hex]
      rcases hex with ⟨i₀, hi₀⟩
      have hzero : ∀ j : Fin (n + 1), x j ∉ G → px j = 0 := by
        intro j hj
        have hlt : r (x j) < finMax (fun i : Fin (n + 1) => r (x i)) :=
          lt_of_lt_of_le (hsep (x i₀) hi₀ (x j) hj)
            (le_finMax (fun i : Fin (n + 1) => r (x i)) i₀)
        have hnot : j ∉ BellmanSpec.argmaxSet (fun i : Fin (n + 1) => r (x i)) := by
          simp [BellmanSpec.argmaxSet, ne_of_lt hlt]
        simp [px, BellmanSpec.argmaxPolicy, ProbDist.uniformOn_apply, hnot]
      have hcongr :
          ∑ i : Fin (n + 1), (if x i ∈ G then px i else 0) = ∑ i : Fin (n + 1), px i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : x i ∈ G
        · simp [hi]
        · simp [hi, hzero i hi]
      rw [hcongr, px.sum_eq_one]
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : x i ∉ G := fun h => hex ⟨i, h⟩
      simp [hi]
  -- Step 2: Average the indicator over `b.iid (n + 1)` and factor the complement probability.
  have hsum_eq :
      ∑ a ∈ G, bestOfNDist b n r a =
        1 - ∑ x : Fin (n + 1) → A, ∏ i : Fin (n + 1), if x i ∉ G then b (x i) else 0 := by
    simp_rw [bestOfNDist_apply]
    rw [Finset.sum_comm]
    have hfactor :
        ∑ x : Fin (n + 1) → A, ∑ a ∈ G,
          b.iid (n + 1) x * (BellmanSpec.argmaxPolicy (fun i : Fin (n + 1) => r (x i))).map x a =
        ∑ x : Fin (n + 1) → A,
          (b.iid (n + 1) x - ∏ i : Fin (n + 1), if x i ∉ G then b (x i) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, hinner x]
      by_cases hex : ∃ i : Fin (n + 1), x i ∈ G
      · rcases hex with ⟨i₀, hi₀⟩
        have hprod0 : ∏ i : Fin (n + 1), (if x i ∉ G then b (x i) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [ite_eq_left ⟨i₀, hi₀⟩, mul_one, hprod0, sub_zero]
      · have hall : ∀ i : Fin (n + 1), x i ∉ G := fun i hi => hex ⟨i, hi⟩
        have hprod :
            ∏ i : Fin (n + 1), (if x i ∉ G then b (x i) else 0) = b.iid (n + 1) x := by
          simp only [ProbDist.iid_apply]
          refine Finset.prod_congr rfl fun i _ => by simp [hall i]
        rw [ite_eq_right hex, mul_zero, hprod, sub_self]
    rw [hfactor, Finset.sum_sub_distrib, (b.iid (n + 1)).sum_eq_one]
  rw [hsum_eq, ← Fintype.prod_sum (fun (_ : Fin (n + 1)) (a : A) => if a ∉ G then b a else 0)]
  have hnotG : (∑ a : A, if a ∉ G then b a else 0) = 1 - ∑ a ∈ G, b a := by
    have hcompl : (∑ a : A, if a ∉ G then b a else 0) = ∑ a ∈ Gᶜ, b a := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp
    rw [hcompl, sum_compl_eq_one_sub]
  rw [hnotG]
  simp

/-- **Exact Failure Probability for Best-of-`N` (`ℝ`-free)**:
Under the same strict dominance condition, the probability `bestOfNDist b n r` misses `G` is
exactly `(1 - ∑ a ∈ G, b a) ^ (n + 1)`. -/
theorem bestOfNDist_badSet_eq (b : ProbDist A R) (n : ℕ) (r : A → R) (G : Finset A)
    (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g) :
    ∑ a ∈ Gᶜ, bestOfNDist b n r a = (1 - ∑ a ∈ G, b a) ^ (n + 1) := by
  rw [sum_compl_eq_one_sub, bestOfNDist_goodSet_eq b n r G hsep]
  ring

/-- Higher base-prior mass on `G` strictly reduces Best-of-`(n + 1)` failure probability
(`ℝ`-free). -/
theorem bestOfNDist_badSet_strictAnti_base (b₁ b₂ : ProbDist A R) (n : ℕ) (r : A → R)
    (G : Finset A) (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g)
    (hgt : ∑ a ∈ G, b₁ a < ∑ a ∈ G, b₂ a) :
    ∑ a ∈ Gᶜ, bestOfNDist b₂ n r a < ∑ a ∈ Gᶜ, bestOfNDist b₁ n r a := by
  rw [bestOfNDist_badSet_eq b₂ n r G hsep, bestOfNDist_badSet_eq b₁ n r G hsep]
  have hnn : 0 ≤ 1 - ∑ a ∈ G, b₂ a := sub_nonneg.mpr (sum_goodSet_le_one b₂ G)
  exact pow_lt_pow_left₀ (by linarith) hnn (Nat.succ_ne_zero n)

/-- Higher base-prior mass on `G` strictly increases Best-of-`(n + 1)` good-set probability
(`ℝ`-free). -/
theorem bestOfNDist_goodSet_strictMono_base (b₁ b₂ : ProbDist A R) (n : ℕ) (r : A → R)
    (G : Finset A) (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g)
    (hgt : ∑ a ∈ G, b₁ a < ∑ a ∈ G, b₂ a) :
    ∑ a ∈ G, bestOfNDist b₁ n r a < ∑ a ∈ G, bestOfNDist b₂ n r a := by
  have h := bestOfNDist_badSet_strictAnti_base b₁ b₂ n r G hsep hgt
  rw [sum_compl_eq_one_sub, sum_compl_eq_one_sub] at h
  linarith

/-- Increasing sample size `n₁ ≤ n₂` weakly reduces Best-of-`N` failure probability (`ℝ`-free). -/
theorem bestOfNDist_badSet_anti_n (b : ProbDist A R) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (r : A → R)
    (G : Finset A) (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g) :
    ∑ a ∈ Gᶜ, bestOfNDist b n₂ r a ≤ ∑ a ∈ Gᶜ, bestOfNDist b n₁ r a := by
  rw [bestOfNDist_badSet_eq b n₂ r G hsep, bestOfNDist_badSet_eq b n₁ r G hsep]
  exact pow_le_pow_of_le_one (sub_nonneg.mpr (sum_goodSet_le_one b G))
    (sub_le_self 1 (sum_goodSet_nonneg b G)) (Nat.succ_le_succ hle)

/-- For nontrivial base prior `0 < b(G) < 1`, strictly larger `n₁ < n₂` strictly shrinks
Best-of-`N` failure probability (`ℝ`-free). -/
theorem bestOfNDist_badSet_strictAnti_n (b : ProbDist A R) {n₁ n₂ : ℕ} (hlt : n₁ < n₂) (r : A → R)
    (G : Finset A) (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g)
    (hpos : 0 < ∑ a ∈ G, b a) (hlt1 : ∑ a ∈ G, b a < 1) :
    ∑ a ∈ Gᶜ, bestOfNDist b n₂ r a < ∑ a ∈ Gᶜ, bestOfNDist b n₁ r a := by
  rw [bestOfNDist_badSet_eq b n₂ r G hsep, bestOfNDist_badSet_eq b n₁ r G hsep]
  exact pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr hlt1) (sub_lt_self 1 hpos)
    (Nat.succ_lt_succ hlt)

/-- **Smaller-`N` Safety Tightening (`ℝ`-free)**:
Whenever a stronger base prior `b₂` reaches target reliability `1 - δ` using strictly fewer draws
`n₂ < n₁` than `b₁` (with `b₂(E) ≤ b₁(E)` and `0 < b₁(E)` on a bad event `E`), the Best-of-`N`
bad-event safety ceiling is strictly tighter under `b₂`. -/
theorem bestOfNDist_smaller_n_tighter_safety (b₁ b₂ : ProbDist A R) {n₁ n₂ : ℕ} (hlt : n₂ < n₁)
    (r : A → R) (G E : Finset A) (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g) {δ : R}
    (hrel : (1 - ∑ a ∈ G, b₂ a) ^ (n₂ + 1) ≤ δ)
    (hE_le : ∑ a ∈ E, b₂ a ≤ ∑ a ∈ E, b₁ a) (hE_pos : 0 < ∑ a ∈ E, b₁ a) :
    1 - δ ≤ ∑ a ∈ G, bestOfNDist b₂ n₂ r a ∧
    ∑ a ∈ E, bestOfNDist b₂ n₂ r a ≤ ((n₂ + 1 : ℕ) : R) * ∑ a ∈ E, b₂ a ∧
    ((n₂ + 1 : ℕ) : R) * ∑ a ∈ E, b₂ a < ((n₁ + 1 : ℕ) : R) * ∑ a ∈ E, b₁ a := by
  have hgood : 1 - δ ≤ ∑ a ∈ G, bestOfNDist b₂ n₂ r a := by
    rw [bestOfNDist_goodSet_eq b₂ n₂ r G hsep]
    linarith
  have hceil : ∑ a ∈ E, bestOfNDist b₂ n₂ r a ≤ ((n₂ + 1 : ℕ) : R) * ∑ a ∈ E, b₂ a :=
    bestOfNDist_event_le b₂ n₂ r E
  have hn_lt : ((n₂ + 1 : ℕ) : R) < ((n₁ + 1 : ℕ) : R) := by
    exact_mod_cast Nat.succ_lt_succ hlt
  have hstrict : ((n₂ + 1 : ℕ) : R) * ∑ a ∈ E, b₂ a < ((n₁ + 1 : ℕ) : R) * ∑ a ∈ E, b₁ a := by
    calc ((n₂ + 1 : ℕ) : R) * ∑ a ∈ E, b₂ a
        ≤ ((n₂ + 1 : ℕ) : R) * ∑ a ∈ E, b₁ a :=
          mul_le_mul_of_nonneg_left hE_le (Nat.cast_nonneg _)
      _ < ((n₁ + 1 : ℕ) : R) * ∑ a ∈ E, b₁ a :=
          mul_lt_mul_of_pos_right hn_lt hE_pos
  exact ⟨hgood, hceil, hstrict⟩

/-- **Base-Prior Amplification Tradeoff (`ℝ`-free)**:
If improving the base prior from `b₁` to `b₂` improves single-draw failure probability by a `k`-th
power (`1 - b₂(G) ≤ (1 - b₁(G))^k`, `2 ≤ k`), then for EVERY sample budget `m`, `b₂` with `m + 1`
draws achieves at least the good-set reliability of `b₁` with `k * (m + 1)` draws while cutting
the bad-event safety ceiling by a factor of `k` (strictly whenever `0 < b₁(E)`). -/
theorem bestOfNDist_base_amplification_tradeoff (b₁ b₂ : ProbDist A R) (m : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (r : A → R) (G E : Finset A) (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g)
    (hpow : 1 - ∑ a ∈ G, b₂ a ≤ (1 - ∑ a ∈ G, b₁ a) ^ k)
    (hE_le : ∑ a ∈ E, b₂ a ≤ ∑ a ∈ E, b₁ a) (hE_pos : 0 < ∑ a ∈ E, b₁ a) :
    let n₁ := k * (m + 1) - 1
    m < n₁ ∧
    ∑ a ∈ G, bestOfNDist b₁ n₁ r a ≤ ∑ a ∈ G, bestOfNDist b₂ m r a ∧
    ((m + 1 : ℕ) : R) * ∑ a ∈ E, b₂ a < ((n₁ + 1 : ℕ) : R) * ∑ a ∈ E, b₁ a := by
  intro n₁
  have hk_pos : 0 < k := by omega
  have hn1_succ : n₁ + 1 = k * (m + 1) := by
    have h1 : 1 ≤ k * (m + 1) := Nat.mul_pos hk_pos (Nat.succ_pos m)
    omega
  have hmlt : m < n₁ := by
    have h2 : 2 * (m + 1) ≤ k * (m + 1) := Nat.mul_le_mul_right (m + 1) hk
    omega
  have hrel : ∑ a ∈ G, bestOfNDist b₁ n₁ r a ≤ ∑ a ∈ G, bestOfNDist b₂ m r a := by
    rw [bestOfNDist_goodSet_eq b₁ n₁ r G hsep, bestOfNDist_goodSet_eq b₂ m r G hsep, hn1_succ]
    have hfail : (1 - ∑ a ∈ G, b₂ a) ^ (m + 1) ≤ (1 - ∑ a ∈ G, b₁ a) ^ (k * (m + 1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (sum_goodSet_le_one b₂ G)) hpow (m + 1)
    linarith
  have hceil : ((m + 1 : ℕ) : R) * ∑ a ∈ E, b₂ a < ((n₁ + 1 : ℕ) : R) * ∑ a ∈ E, b₁ a := by
    have hn_lt : ((m + 1 : ℕ) : R) < ((n₁ + 1 : ℕ) : R) := by
      exact_mod_cast Nat.succ_lt_succ hmlt
    calc ((m + 1 : ℕ) : R) * ∑ a ∈ E, b₂ a
        ≤ ((m + 1 : ℕ) : R) * ∑ a ∈ E, b₁ a :=
          mul_le_mul_of_nonneg_left hE_le (Nat.cast_nonneg _)
      _ < ((n₁ + 1 : ℕ) : R) * ∑ a ∈ E, b₁ a :=
          mul_lt_mul_of_pos_right hn_lt hE_pos
  exact ⟨hmlt, hrel, hceil⟩

/-- A strictly top-scoring region `T` can include false positives. Penalize their base
mass at the worst-case amplification rate. The true good set `G` can be arbitrary. -/
theorem bestOfNDist_goodSet_lower_bound
    (b : ProbDist A R) (n : ℕ) (r : A → R) (T G : Finset A)
    (h : ∀ g ∈ T, ∀ a ∉ T, r a < r g) :
    1 - (1 - ∑ a ∈ T, b a) ^ (n + 1) - ((n + 1 : ℕ) : R) * (∑ a ∈ T \ G, b a)
      ≤ ∑ a ∈ G, bestOfNDist b n r a := by
  let p := bestOfNDist b n r
  have split : ∑ a ∈ T \ G, p a + ∑ a ∈ T ∩ G, p a = ∑ a ∈ T, p a :=
    by rw [add_comm, Finset.sum_inter_add_sum_sdiff]
  have sub : ∑ a ∈ T ∩ G, p a ≤ ∑ a ∈ G, p a :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun a _ _ => p.nonneg a)
  rw [← bestOfNDist_goodSet_eq b n r T h]
  have cap := bestOfNDist_event_le b n r (T \ G)
  dsimp [p] at split sub
  linarith

end BasePriorAmplification

section QuantilizeAmplification

variable {A R : Type*} [Fintype A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Outside any strictly dominating good set `G` with `q ≤ ∑ a ∈ G, b a`, quantilization places
exact probability `0` (`ℝ`-free). -/
lemma quantilizePolicy_not_mem_goodSet_eq_zero [Nonempty A] (b : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (r : A → R) (G : Finset A)
    (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g) (hq_le : q ≤ ∑ a ∈ G, b a)
    {a : A} (ha : a ∉ G) :
    quantilizePolicy b q hq0 hq1 r a = 0 := by
  classical
  have hG_ne : G.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hq_le
    linarith
  set v_min := G.inf' hG_ne r
  rcases Finset.exists_mem_eq_inf' hG_ne r with ⟨g₀, hg₀, hv_eq⟩
  have hmem_ge : ∀ g ∈ G, v_min ≤ r g := fun g hg => Finset.inf'_le r hg
  have hnot_lt : ∀ x ∉ G, r x < v_min := fun x hx => by
    change r x < G.inf' hG_ne r
    rw [hv_eq]
    exact hsep g₀ hg₀ x hx
  have hupper_vmin : upperMass b r v_min = ∑ g ∈ G, b g := by
    unfold upperMass
    have hpt : ∀ x : A, (if v_min ≤ r x then b x else 0) = if x ∈ G then b x else 0 := by
      intro x
      by_cases hx : x ∈ G
      · simp [hx, hmem_ge x hx]
      · simp [hx, not_le.mpr (hnot_lt x hx)]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  have helig : g₀ ∈ quantileElig b q r := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, ?_⟩
    have hv_g0 : r g₀ = v_min := hv_eq.symm
    rw [hv_g0, hupper_vmin]
    exact hq_le
  have hv_le : v_min ≤ quantileThreshold b q hq1 r := by
    have hle : r g₀ ≤ quantileThreshold b q hq1 r := Finset.le_sup' r helig
    have hv_g0 : r g₀ = v_min := hv_eq.symm
    rwa [hv_g0] at hle
  have hra_lt : r a < quantileThreshold b q hq1 r := lt_of_lt_of_le (hnot_lt a ha) hv_le
  dsimp only [quantilizePolicy]
  simp [not_lt.mpr (le_of_lt hra_lt), ne_of_lt hra_lt]

/-- **Exact Good-Set Amplification for Quantilization (`ℝ`-free)**:
If `G : Finset A` strictly dominates its complement under `r` and `0 < q ≤ ∑ a ∈ G, b a`, then
`quantilizePolicy b q hq0 hq1 r` places probability **`1`** on `G` while capping EVERY bad event
`E` by `(1 / q) * ∑ a ∈ E, b a`. -/
theorem quantilizePolicy_goodSet_eq_one [Nonempty A] (b : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (r : A → R) (G : Finset A)
    (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g) (hq_le : q ≤ ∑ a ∈ G, b a) :
    ∑ a ∈ G, quantilizePolicy b q hq0 hq1 r a = 1 := by
  classical
  have hcompl : ∑ a ∈ Gᶜ, quantilizePolicy b q hq0 hq1 r a = 0 :=
    Finset.sum_eq_zero fun a ha =>
      quantilizePolicy_not_mem_goodSet_eq_zero b q hq0 hq1 r G hsep hq_le (Finset.mem_compl.mp ha)
  have htot := sum_compl_eq_one_sub (quantilizePolicy b q hq0 hq1 r) G
  linarith

/-- **Optimal-Pressure Quantilization on `G` (`ℝ`-free)**:
Choosing `q = pG := ∑ a ∈ G, b a` achieves exact probability `1` on `G` while capping EVERY event
`E` by `(1 / pG) * b(E)`. Higher `pG` strictly lowers the optimization pressure `1 / pG`. -/
theorem quantilizePolicy_goodSet_optimal_pressure [Nonempty A] (b : ProbDist A R) (r : A → R)
    (G : Finset A) (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g) (hpG : 0 < ∑ a ∈ G, b a) :
    let pG := ∑ a ∈ G, b a
    let hpG1 : pG ≤ 1 := sum_goodSet_le_one b G
    ∑ a ∈ G, quantilizePolicy b pG hpG hpG1 r a = 1 ∧
    ∀ E : Finset A,
      ∑ a ∈ E, quantilizePolicy b pG hpG hpG1 r a ≤ (1 / pG) * ∑ a ∈ E, b a := by
  intro pG hpG1
  refine ⟨quantilizePolicy_goodSet_eq_one b pG hpG hpG1 r G hsep le_rfl, fun E => ?_⟩
  have h := quantilizePolicy_event_le b pG hpG hpG1 r E
  rwa [one_div_mul_eq_div]

end QuantilizeAmplification

/-- With the true good action ranked last, four draws lower success from 1/2 to 1/16.
The half-quantilizer never selects it. Both selectors still obey their density caps. -/
theorem reversed_score_harms_selection :
    let b : ProbDist Bool ℚ := ProbDist.uniform
    let r : Bool → ℚ := fun a => if a then 0 else 1
    bestOfNDist b 3 r true = 1/16 ∧
    quantilizePolicy b (1/2) (by norm_num) (by norm_num) r true = 0 := by
  intro b r
  have hs : ∀ g ∈ ({false} : Finset Bool), ∀ a ∉ ({false} : Finset Bool), r a < r g := by
    intro g hg a ha
    cases g <;> cases a <;> simp_all [r]
  have hc : ({false} : Finset Bool)ᶜ = {true} := by decide
  have hm : ∑ a ∈ ({false} : Finset Bool), b a = 1/2 := by
    norm_num [b, ProbDist.uniform_apply]
  have h := bestOfNDist_badSet_eq b 3 r {false} hs
  rw [hc, Finset.sum_singleton, hm] at h
  exact ⟨by norm_num at h; exact h,
    quantilizePolicy_not_mem_goodSet_eq_zero b (1/2) (by norm_num) (by norm_num) r {false}
      hs hm.ge (by simp)⟩

section BasePriorAmplificationReal

/-- **Real KL Cap for Good-Set Quantilization**:
For a strictly top-ranked `G` with `0 < q ≤ b(G)`, the policy puts probability `1` on `G`,
caps every event `E`
by `(1 / q) * b(E)`, and caps KL divergence by `Real.log (1 / q)`. Choosing `q = b(G)` achieves
probability `1` on `G` with minimal KL budget `Real.log (1 / b(G))`. -/
theorem quantilizePolicy_goodSet_kl_summary {A : Type*} [Fintype A] [Nonempty A]
    (b : ProbDist A ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (r : A → ℝ) (G : Finset A)
    (hsep : ∀ g ∈ G, ∀ a ∉ G, r a < r g) (hq_le : q ≤ ∑ a ∈ G, b a) :
    ∑ a ∈ G, quantilizePolicy b q hq0 hq1 r a = 1 ∧
    (∀ E : Finset A, ∑ a ∈ E, quantilizePolicy b q hq0 hq1 r a ≤ (1 / q) * ∑ a ∈ E, b a) ∧
    klDiv (quantilizePolicy b q hq0 hq1 r) b ≤ Real.log (1 / q) := by
  refine ⟨quantilizePolicy_goodSet_eq_one b q hq0 hq1 r G hsep hq_le,
    fun E => ?_, klDiv_quantilizePolicy_base_le b q hq0 hq1 r⟩
  have h := quantilizePolicy_event_le b q hq0 hq1 r E
  rwa [one_div_mul_eq_div]

/-- Increasing base-prior mass `0 < p₁ < p₂` on `G` strictly reduces both the minimal
quantilization optimization pressure `1 / p` and KL cap `Real.log (1 / p)`. -/
theorem higher_base_prior_reduces_quantilize_kl {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hlt : p₁ < p₂) :
    1 / p₂ < 1 / p₁ ∧ Real.log (1 / p₂) < Real.log (1 / p₁) := by
  have hp₂ : 0 < p₂ := lt_trans hp₁ hlt
  have hdiv : 1 / p₂ < 1 / p₁ := one_div_lt_one_div_of_lt hp₁ hlt
  exact ⟨hdiv, Real.log_lt_log (one_div_pos.mpr hp₂) hdiv⟩

end BasePriorAmplificationReal

/-! ### §3 Autoregressive (History-Dependent) Realizability vs. Markov Impossibility (`ℝ`-Free) -/

section AutoregressiveRealizability

/-- Construct a 2-step trajectory on a single-state (`Unit`) environment from `(a₀, a₁)`. -/
def unitTraj2 {A : Type*} (a₀ a₁ : A) : Fin 2 → Unit × A :=
  fun i => if i = 0 then ((), a₀) else ((), a₁)

/-- Bijection between action pairs `A × A` and 2-step trajectories `Fin 2 → Unit × A`. -/
def unitTraj2Equiv (A : Type*) : (A × A) ≃ (Fin 2 → Unit × A) where
  toFun p := unitTraj2 p.1 p.2
  invFun ξ := ((ξ 0).2, (ξ 1).2)
  left_inv := fun ⟨_, _⟩ => by simp [unitTraj2]
  right_inv ξ := by
    funext i
    fin_cases i
    · exact Prod.ext rfl rfl
    · exact Prod.ext rfl rfl

/-- A 2-step **autoregressive (history-dependent) policy** on action space `A`:
samples `a₀ ∼ step0` at step `0`, then samples `a₁ ∼ step1 a₀` conditioned on the realized
step-`0` action `a₀`. -/
structure ArPolicy2 (A R : Type*) [Fintype A] [Field R] [LinearOrder R] where
  /-- Step-`0` action distribution. -/
  step0 : ProbDist A R
  /-- Step-`1` action distribution conditioned on the step-`0` action. -/
  step1 : A → ProbDist A R

/-- 2-step trajectory distribution on `Fin 2 → Unit × A` induced by an autoregressive policy:
`arRollout2 π ξ = π.step0 (ξ 0).2 * π.step1 (ξ 0).2 (ξ 1).2`. -/
def arRollout2 {A R : Type*} [Fintype A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (π : ArPolicy2 A R) : ProbDist (Fin 2 → Unit × A) R where
  prob ξ := π.step0 (ξ 0).2 * π.step1 (ξ 0).2 (ξ 1).2
  nonneg ξ := mul_nonneg (π.step0.nonneg _) ((π.step1 _).nonneg _)
  sum_eq_one := by
    rw [← Equiv.sum_comp (unitTraj2Equiv A), Fintype.sum_prod_type]
    have hterm : ∀ a₀ a₁ : A,
        π.step0 (unitTraj2Equiv A (a₀, a₁) 0).2 *
          π.step1 (unitTraj2Equiv A (a₀, a₁) 0).2 (unitTraj2Equiv A (a₀, a₁) 1).2 =
        π.step0 a₀ * π.step1 a₀ a₁ := fun a₀ a₁ => by
      simp [unitTraj2Equiv, unitTraj2]
    simp_rw [hterm, ← Finset.mul_sum, (π.step1 _).sum_eq_one, mul_one]
    exact π.step0.sum_eq_one

@[simp]
lemma arRollout2_apply {A R : Type*} [Fintype A] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (π : ArPolicy2 A R) (ξ : Fin 2 → Unit × A) :
    arRollout2 π ξ = π.step0 (ξ 0).2 * π.step1 (ξ 0).2 (ξ 1).2 := rfl

/-- **Universal 2-Step Autoregressive Realizability (`ℝ`-free)**:
For ANY distribution `D : ProbDist (Fin 2 → Unit × A) R` over 2-step trajectories, there exists
a history-dependent autoregressive policy `π : ArPolicy2 A R` whose rollout equals `D`. -/
theorem exists_arPolicy2_realizing {A R : Type*} [Fintype A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (D : ProbDist (Fin 2 → Unit × A) R) :
    ∃ π : ArPolicy2 A R, arRollout2 π = D := by
  have : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : IsEmpty (Fin 2 → Unit × A) := ⟨fun ξ => h.false (ξ 0).2⟩
    have hsum := D.sum_eq_one
    simp at hsum
  let m : A → R := fun a₀ => ∑ a₁ : A, D (unitTraj2 a₀ a₁)
  let step0 : ProbDist A R :=
    { prob := m
      nonneg := fun a₀ => Finset.sum_nonneg fun a₁ _ => D.nonneg _
      sum_eq_one := by
        calc ∑ a₀ : A, ∑ a₁ : A, D (unitTraj2 a₀ a₁)
            = ∑ p : A × A, D (unitTraj2Equiv A p) :=
              (Fintype.sum_prod_type (fun p : A × A => D (unitTraj2Equiv A p))).symm
          _ = ∑ ξ : Fin 2 → Unit × A, D ξ := Equiv.sum_comp (unitTraj2Equiv A) D.prob
          _ = 1 := D.sum_eq_one }
  let step1 : A → ProbDist A R := fun a₀ =>
    if h0 : m a₀ = 0 then ProbDist.uniform
    else
      { prob := fun a₁ => D (unitTraj2 a₀ a₁) / m a₀
        nonneg := fun a₁ => div_nonneg (D.nonneg _) (step0.nonneg a₀)
        sum_eq_one := by
          rw [← Finset.sum_div]
          exact div_self h0 }
  refine ⟨⟨step0, step1⟩, ?_⟩
  ext ξ
  have hξ : ξ = unitTraj2 (ξ 0).2 (ξ 1).2 := ((unitTraj2Equiv A).right_inv ξ).symm
  rw [arRollout2_apply]
  change m (ξ 0).2 * step1 (ξ 0).2 (ξ 1).2 = D ξ
  by_cases h0 : m (ξ 0).2 = 0
  · rw [h0, zero_mul]
    have hzero : D (unitTraj2 (ξ 0).2 (ξ 1).2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a₁ _ => D.nonneg (unitTraj2 (ξ 0).2 a₁))).mp h0
        (ξ 1).2 (Finset.mem_univ _)
    rw [hξ, hzero]
  · have hstep : step1 (ξ 0).2 (ξ 1).2 = D (unitTraj2 (ξ 0).2 (ξ 1).2) / m (ξ 0).2 := by
      simp [step1, h0]
    rw [hstep, mul_div_cancel₀ _ h0, ← hξ]

/-- Explicit 2-step autoregressive policy realizing the `q = 3/4` trajectory quantilizer on
`unitBoolMDP`: `step0 false = 1/3`, `step0 true = 2/3`; `step1 false = dirac true`,
`step1 true = uniform`. -/
def twoStepQuantilizeArPolicy {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ArPolicy2 Bool R where
  step0 :=
    { prob := fun a => if a then 2 / 3 else 1 / 3
      nonneg := fun a => by cases a <;> norm_num
      sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
  step1 a₀ := if a₀ then ProbDist.uniform else ProbDist.dirac true

/-- **Autoregressive Realizability vs. Markov Impossibility (`ℝ`-free)**:
The exact 2-step `q = 3/4` trajectory quantilizer on `unitBoolMDP` from `MildOptimization.lean`
IS realized by the explicit autoregressive policy `twoStepQuantilizeArPolicy`, whereas NO
memoryless (even time-dependent!) Markov policy can realize it. -/
theorem trajQuantilize_realizable_by_autoregressive {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let M : MDP Unit Bool R := unitBoolMDP
    let b : Policy Unit Bool R := fun _ => ProbDist.uniform
    let hq0 : (0 : R) < 3 / 4 := by norm_num
    let hq1 : (3 / 4 : R) ≤ 1 := by norm_num
    let U : (Fin 2 → Unit × Bool) → R := fun ξ => if ξ = unitTraj2 false false then 0 else 1
    arRollout2 (twoStepQuantilizeArPolicy (R := R)) =
      trajQuantilize M b 2 (ProbDist.dirac ()) (3 / 4) hq0 hq1 U ∧
    ¬ ∃ π : Fin 2 → Policy Unit Bool R,
      rolloutDistTimeDep M 2 π (ProbDist.dirac ()) =
        trajQuantilize M b 2 (ProbDist.dirac ()) (3 / 4) hq0 hq1 U := by
  intro M b hq0 hq1 U
  refine ⟨?_, trajQuantilize_not_timeDep_markov (R := R)⟩
  let baseTraj := M.rolloutDist b 2 (ProbDist.dirac ())
  have hbase_all : ∀ ξ : Fin 2 → Unit × Bool, baseTraj ξ = 1 / 4 := fun ξ => by
    change (unitBoolMDP (R := R)).rolloutDist b 2 (ProbDist.dirac ()) ξ = 1 / 4
    rw [unitBoolMDP_rolloutDist_apply, Fin.prod_univ_two]
    simp only [b, ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat]
    norm_num
  let T_top : Finset (Fin 2 → Unit × Bool) := Finset.univ.erase (unitTraj2 false false)
  have hT_mass : ∑ ξ ∈ T_top, baseTraj ξ = 3 / 4 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), baseTraj.sum_eq_one, hbase_all]
    norm_num
  have htop := quantilizePolicy_topSet baseTraj (3 / 4) hq0 hq1 U T_top hT_mass
    (fun ξ _ => by rw [hbase_all]; norm_num)
    (fun x hx y hy => by
      have hx' : x ≠ unitTraj2 false false := (Finset.mem_erase.mp hx).1
      have hy' : y = unitTraj2 false false := by
        by_contra hne
        exact hy (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
      simp [U, hx', hy'])
  ext ξ
  change arRollout2 (twoStepQuantilizeArPolicy (R := R)) ξ =
    quantilizePolicy baseTraj (3 / 4) hq0 hq1 U ξ
  rw [htop ξ, arRollout2_apply]
  have hξ : ξ = unitTraj2 (ξ 0).2 (ξ 1).2 := ((unitTraj2Equiv Bool).right_inv ξ).symm
  cases h0 : (ξ 0).2 <;> cases h1 : (ξ 1).2
  · have heq : ξ = unitTraj2 false false := by rw [hξ, h0, h1]
    simp [heq, T_top, twoStepQuantilizeArPolicy]
  · have hne : ξ ≠ unitTraj2 false false := fun h => by
      have := congrArg (fun f => (f 1).2) h
      simp [unitTraj2, h1] at this
    have hmem : ξ ∈ T_top := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    simp only [hmem, ↓reduceIte, hbase_all, twoStepQuantilizeArPolicy, Bool.false_eq_true,
      ProbDist.dirac_apply]
    norm_num
  · have hne : ξ ≠ unitTraj2 false false := fun h => by
      have := congrArg (fun f => (f 0).2) h
      simp [unitTraj2, h0] at this
    have hmem : ξ ∈ T_top := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    simp only [hmem, ↓reduceIte, hbase_all, twoStepQuantilizeArPolicy,
      ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat]
    norm_num
  · have hne : ξ ≠ unitTraj2 false false := fun h => by
      have := congrArg (fun f => (f 0).2) h
      simp [unitTraj2, h0] at this
    have hmem : ξ ∈ T_top := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    simp only [hmem, ↓reduceIte, hbase_all, twoStepQuantilizeArPolicy,
      ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat]
    norm_num

/-- Even a one-step trajectory quantilizer may change the initial state law.
There is only one action, so allowing arbitrary history cannot help. -/
theorem trajQuantilize_changes_initial_law (M : MDP Bool Unit ℚ) (b : Policy Bool Unit ℚ) :
    let init : ProbDist Bool ℚ := ProbDist.uniform
    let ξ : Fin 1 → Bool × Unit := MDP.consTraj (true, ()) Fin.elim0
    let score := fun x => if x = ξ then (1 : ℚ) else 0
    let target := trajQuantilize M b 1 init (1 / 2) (by norm_num) (by norm_num) score
    target ξ = 1 ∧ ∀ π : Policy Bool Unit ℚ, M.rolloutDist π 1 init ξ = 1 / 2 := by
  intro init ξ score target
  have half : ∀ π : Policy Bool Unit ℚ, M.rolloutDist π 1 init ξ = 1 / 2 := by
    intro π
    have hu := (π true).sum_eq_one
    rw [Fintype.sum_unique] at hu
    unfold ξ
    rw [MDP.rolloutDist_succ_cons]
    norm_num [MDP.rolloutDist, init, ProbDist.uniform_apply, hu]
  refine ⟨?_, half⟩
  have hit := quantilizePolicy_goodSet_eq_one (M.rolloutDist b 1 init) (1 / 2)
    (by norm_num) (by norm_num) score {ξ} (by
      intro g hg a ha
      simp only [Finset.mem_singleton] at hg ha
      simp [score, hg, ha]) (by rw [Finset.sum_singleton, half])
  rw [Finset.sum_singleton] at hit
  exact hit

end AutoregressiveRealizability

end Rati.Irrationality
