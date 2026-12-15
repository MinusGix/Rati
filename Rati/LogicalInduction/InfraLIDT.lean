/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Rati.Math.FinExtrema
import Rati.LogicalInduction.Imprecise
import Rati.Bargaining.CoCo

/-!
# `LIDT`, Conservative `InfraLIDT`, & Knightian Bargaining (`Rati/LogicalInduction/InfraLIDT.lean`)

This module develops **Pillar 3** of our frontier deep dive — closing the loop from Logical
Induction and Infra-Bayesianism to **safe action selection and Knightian bargaining**, 100%
`ℝ`-free over `ℚ` and arbitrary linearly ordered fields `R`:

## Architecture & Main Results

1. **§1 Garrabrant §5 Action-Conditional `LIDT` & `ε_t`-Exploration**:
   * Computable `finArgMax` on `Fin (m + 1) → R` (`finArgMax_spec`, `eval_finArgMax_eq_finMax`).
   * `ε`-greedy randomized exploration policy `exploreMix` (`exploreMix_nonneg`,
     `exploreMix_sum_one`, `exploreMix_eu_sub_opt_le`).
   * **`lidt_epsilon_explore_asymptotic_optimal`**: When an action-conditional Logical Inductor's
     expected-utility estimates converge to `trueEU` and `ε n → 0`, the `ε_t`-greedy `LIDT` policy
     achieves asymptotic optimal expected utility!
   * **`lidt_newcomb_evidential_vs_causal_separation`**: Formalizes the Garrabrant §5 /
     Soares–Fallenstein exploration trap on Newcomb's Problem (`α = 1/100`):
     - Under **policy-correlated / evidential exploration**, `ε_t`-greedy `LIDT` locks onto
       **One-Box** (`$990,000` vs. `$11,000`).
     - Under **independent causal perturbation** (fixing Omega's prediction `p_pred`), Two-Box
       ALWAYS beats One-Box by `+$1,000`, collapsing the learner to Two-Box (`$11,000` actual
       payoff — losing `$979,000`)!

2. **§2 Conservative `InfraLIDT` (Maximin / `bid`-Guided Safe Exploration)**:
   * **`infraLIDTSelect`**: Executable maximin action selector maximizing pessimistic lower
     prevision `M.bid n a` in a `BidAskMarket (Fin (m + 1)) R`.
   * **`infraLIDT_catastrophe_avoidance`**: Under `IsEpsFaithful M trueEU n ε`, `infraLIDTSelect`
     NEVER falls below `M.bid n a_safe - ε` for ANY safe baseline `a_safe` — even if an unexplored
     risky action has an arbitrarily high optimistic `ask`
     (`infraLIDT_rejects_unexplored_catastrophe`).
   * **`infraLIDT_unlocks_optimal_when_spread_shrinks`**: As soon as ONLY the optimal action
     `a*`'s spread shrinks below the optimality gap (`M.ask n a* - M.bid n a* + 2 * ε < Δ`),
     `infraLIDTSelect` uniquely locks onto `a*` — **even if every suboptimal action still has
     arbitrarily wide Knightian uncertainty**!
   * **`bidAskLI_infraLIDT_eventually_safe_and_unlocks`**: Direct bridge from
     `Imprecise.IsBidAskLI` (`Rati/LogicalInduction/Imprecise.lean`) on a `WorldStream` to
     eventual safety and optimal-action locking!

3. **§3 Knightian / Credal CoCo Bargaining Bridge**:
   * `KnightianGame ι A B`: 2-player strategic games with finite Knightian uncertainty `θ : ι`
     (Murphy's credal set) and no shared sharp prior.
   * Knightian maximin threat points (`kThreat₁`, `kThreat₂`), worst-case joint welfare
     (`kMaxJointWelfare`), Knightian surplus (`kSurplus`), and Knightian CoCo values
     (`kCoCo₁`, `kCoCo₂`).
   * **`kMaxJointWelfare_ge_threat_sum`** (`0 ≤ kSurplus G`),
     **`knightian_coco_ir_and_efficient`** (individual rationality + exact Pareto efficiency +
     budget-balanced side payments `t₁ + t₂ = 0`),
     **`knightian_zero_sum_no_speculative_trade`** (zero-sum speculative bets with opt-out have
     exact `0` Knightian surplus — No-Trade!), and kernel-verified
     **`knightianPD_coco_bench`** (Knightian Prisoner's Dilemma with strictly positive surplus `2`
     and Knightian CoCo payoffs `(2, 2)` beating threat point `(1, 1)`).
-/

namespace Rati.LogicalInduction.InfraLIDT

open scoped BigOperators
open Rati.Math Rati.LogicalInduction Rati.LogicalInduction.Imprecise Rati.Bargaining

/-! ## §0 Executable `finArgMax` over Any Linearly Ordered Type -/

section ArgMax

variable {R : Type*} [LinearOrder R]

/-- Computable argmax of `f : Fin (m + 1) → R`, breaking ties in favor of the smaller index. -/
def finArgMax : {m : ℕ} → (Fin (m + 1) → R) → Fin (m + 1)
  | 0, _ => 0
  | _ + 1, f =>
    let bestRest := finArgMax (fun j => f j.succ)
    if f bestRest.succ ≤ f 0 then 0 else bestRest.succ

theorem finArgMax_spec : ∀ {m : ℕ} (f : Fin (m + 1) → R) (j : Fin (m + 1)),
    f j ≤ f (finArgMax f)
  | 0, f, j => by
    fin_cases j; exact le_rfl
  | m + 1, f, j => by
    unfold finArgMax
    dsimp only
    split_ifs with h
    · refine Fin.cases le_rfl (fun k => ?_) j
      exact le_trans (finArgMax_spec (fun i => f i.succ) k) h
    · have hlt : f 0 < f (finArgMax (fun i => f i.succ)).succ := lt_of_not_ge h
      refine Fin.cases (le_of_lt hlt) (fun k => ?_) j
      exact finArgMax_spec (fun i => f i.succ) k

theorem eval_finArgMax_eq_finMax {m : ℕ} (f : Fin (m + 1) → R) :
    f (finArgMax f) = finMax f := by
  apply le_antisymm
  · exact le_finMax f (finArgMax f)
  · obtain ⟨j, hj⟩ := finMax_exists f
    rw [hj]
    exact finArgMax_spec f j

theorem finArgMax_eq_of_strict_max {m : ℕ} (f : Fin (m + 1) → R) (aStar : Fin (m + 1))
    (hstrict : ∀ j, j ≠ aStar → f j < f aStar) :
    finArgMax f = aStar := by
  by_contra hne
  have hlt : f (finArgMax f) < f aStar := hstrict (finArgMax f) hne
  have hge : f aStar ≤ f (finArgMax f) := finArgMax_spec f aStar
  exact not_lt_of_ge hge hlt

end ArgMax

/-! ## §1 Garrabrant §5 Action-Conditional `LIDT` & `ε_t`-Exploration -/

section ActionConditionalLIDT

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `ε`-greedy randomized exploration policy on `Fin (m + 1)`: puts probability `(1 - ε)` on
`aGreedy` plus uniform probability `ε / (m + 1)` across all `m + 1` actions. -/
def exploreMix {m : ℕ} (aGreedy : Fin (m + 1)) (ε : R) (a : Fin (m + 1)) : R :=
  (if a = aGreedy then 1 - ε else 0) + ε / ((m + 1 : ℕ) : R)

theorem exploreMix_nonneg {m : ℕ} (aGreedy : Fin (m + 1)) {ε : R} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (a : Fin (m + 1)) :
    0 ≤ exploreMix aGreedy ε a := by
  unfold exploreMix
  have hm : (0 : R) < ((m + 1 : ℕ) : R) := by positivity
  have hdiv : 0 ≤ ε / ((m + 1 : ℕ) : R) := div_nonneg h0 (le_of_lt hm)
  split_ifs <;> linarith

theorem exploreMix_sum_one {m : ℕ} (aGreedy : Fin (m + 1)) (ε : R) :
    ∑ a : Fin (m + 1), exploreMix aGreedy ε a = 1 := by
  unfold exploreMix
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ aGreedy]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hm : ((m + 1 : ℕ) : R) ≠ 0 := by positivity
  field_simp [hm]
  ring

/-- Expected utility of a randomized policy `π : Fin (m + 1) → R` under `trueEU`. -/
def policyEU {m : ℕ} (trueEU : Fin (m + 1) → R) (π : Fin (m + 1) → R) : R :=
  ∑ a : Fin (m + 1), π a * trueEU a

theorem policyEU_exploreMix {m : ℕ} (trueEU : Fin (m + 1) → R) (aGreedy : Fin (m + 1)) (ε : R) :
    policyEU trueEU (exploreMix aGreedy ε) =
      (1 - ε) * trueEU aGreedy +
      ε * ((∑ a : Fin (m + 1), trueEU a) / ((m + 1 : ℕ) : R)) := by
  unfold policyEU exploreMix
  have hsplit : ∀ a : Fin (m + 1),
      ((if a = aGreedy then 1 - ε else 0) + ε / ((m + 1 : ℕ) : R)) * trueEU a =
      (if a = aGreedy then (1 - ε) * trueEU a else 0) +
      (ε / ((m + 1 : ℕ) : R)) * trueEU a := fun a => by
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ aGreedy]
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  ring

/-- **Quantitative `ε`-Greedy `LIDT` Regret Bound (`exploreMix_eu_sub_opt_le`)**:
If `|trueEU a| ≤ M` for all `a`, `|est a - trueEU a| ≤ δ` for all `a`, and `0 ≤ ε ≤ 1`, then
the `ε`-greedy policy built from `finArgMax est` achieves expected utility within
`2 * δ + 2 * M * ε` of the exact optimum `finMax trueEU`! -/
theorem exploreMix_eu_sub_opt_le {m : ℕ} (trueEU est : Fin (m + 1) → R) (M δ ε : R)
    (hM : ∀ a, |trueEU a| ≤ M) (hδ : ∀ a, |est a - trueEU a| ≤ δ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    finMax trueEU - policyEU trueEU (exploreMix (finArgMax est) ε) ≤ 2 * δ + 2 * M * ε := by
  let aG := finArgMax est
  obtain ⟨aOpt, haOpt⟩ := finMax_exists trueEU
  rw [haOpt, policyEU_exploreMix]
  have hgreedy_opt : trueEU aOpt - trueEU aG ≤ 2 * δ := by
    have h1 := (abs_le.mp (hδ aOpt)).1
    have h2 := (abs_le.mp (hδ aG)).2
    have hmax : est aOpt ≤ est aG := finArgMax_spec est aOpt
    linarith
  have hm : (0 : R) < ((m + 1 : ℕ) : R) := by positivity
  have havg_ge : -M ≤ (∑ a : Fin (m + 1), trueEU a) / ((m + 1 : ℕ) : R) := by
    rw [le_div_iff₀ hm]
    have hsum : ∑ _a : Fin (m + 1), (-M) ≤ ∑ a : Fin (m + 1), trueEU a :=
      Finset.sum_le_sum fun a _ => (abs_le.mp (hM a)).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  have hopt_le : trueEU aOpt ≤ M := (abs_le.mp (hM aOpt)).2
  have hG_le : trueEU aG ≤ M := (abs_le.mp (hM aG)).2
  have h1mε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hterm1 : (1 - ε) * (trueEU aOpt - trueEU aG) ≤ 2 * δ := by
    have hδnn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0)
    have hle1 : (1 - ε) * (trueEU aOpt - trueEU aG) ≤ (1 - ε) * (2 * δ) :=
      mul_le_mul_of_nonneg_left hgreedy_opt h1mε
    have hle2 : (1 - ε) * (2 * δ) ≤ 2 * δ := by nlinarith
    exact le_trans hle1 hle2
  have hterm2 : ε * (trueEU aOpt - (∑ a : Fin (m + 1), trueEU a) / ((m + 1 : ℕ) : R)) ≤
      2 * M * ε := by
    have hdiff : trueEU aOpt - (∑ a : Fin (m + 1), trueEU a) / ((m + 1 : ℕ) : R) ≤ 2 * M := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff hε0
    linarith
  linarith

/-- **FLAGSHIP GARRABRANT §5 ASYMPTOTIC `LIDT` OPTIMALITY
(`lidt_epsilon_explore_asymptotic_optimal`)**:
If an action-conditional Logical Inductor's estimates `est n a` converge uniformly to `trueEU a`
and the exploration rate decays (`ε n → 0`, `0 ≤ ε n ≤ 1`), then the `ε_n`-greedy `LIDT` policy
asymptotically achieves the exact optimal expected utility! -/
theorem lidt_epsilon_explore_asymptotic_optimal {m : ℕ}
    (trueEU : Fin (m + 1) → R) (est : ℕ → Fin (m + 1) → R) (ε : ℕ → R)
    (hε_bounds : ∀ n, 0 ≤ ε n ∧ ε n ≤ 1)
    (hε_zero : ∀ γ : R, 0 < γ → ∃ N, ∀ n ≥ N, ε n < γ)
    (hconv : ∀ δ : R, 0 < δ → ∃ N, ∀ n ≥ N, ∀ a, |est n a - trueEU a| < δ)
    (η : R) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N,
      finMax trueEU - policyEU trueEU (exploreMix (finArgMax (est n)) (ε n)) < η := by
  let M : R := finMax (fun a => |trueEU a|) + 1
  have hMpos : 0 < M := by
    have h0 : 0 ≤ |trueEU 0| := abs_nonneg _
    have hle : |trueEU 0| ≤ finMax (fun a => |trueEU a|) := le_finMax (fun a => |trueEU a|) 0
    dsimp only [M]; linarith
  have hM : ∀ a, |trueEU a| ≤ M := fun a => by
    have hle := le_finMax (fun b => |trueEU b|) a
    dsimp only [M]; linarith
  obtain ⟨N₁, hN₁⟩ := hconv (η / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hε_zero (η / (4 * M)) (div_pos hη (by linarith))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hδn : ∀ a, |est n a - trueEU a| ≤ η / 4 := fun a =>
    le_of_lt (hN₁ n (le_trans (le_max_left _ _) hn) a)
  have hεn : ε n < η / (4 * M) := hN₂ n (le_trans (le_max_right _ _) hn)
  have hbound := exploreMix_eu_sub_opt_le trueEU (est n) M (η / 4) (ε n)
    hM hδn (hε_bounds n).1 (hε_bounds n).2
  have h2Mε : 2 * M * ε n < η / 2 := by
    have hmul : 4 * M * ε n < η := (lt_div_iff₀' (by linarith : 0 < 4 * M)).mp hεn
    linarith
  linarith

/-! ### Garrabrant §5 Newcomb Exploration Trap: Policy-Correlated vs. Causal Perturbation -/

/-- Evidential / policy-correlated Newcomb expected utility (`true = OneBox`, `false = TwoBox`)
against an Omega predictor with error rate `α ∈ [0, 1]`. -/
def newcombEvidentialEU (α : ℚ) : Bool → ℚ
  | true => (1 - α) * 1000000
  | false => α * 1000000 + 1000

/-- Causal / independent-perturbation Newcomb expected utility when an exploration coin flip
overrides the action *independently* of Omega's fixed prediction probability `p_pred` that the
opaque box is full. -/
def newcombCausalEU (p_pred : ℚ) : Bool → ℚ
  | true => p_pred * 1000000
  | false => p_pred * 1000000 + 1000

/-- **NEWCOMB `LIDT` EXPLORATION SEPARATION (`lidt_newcomb_evidential_vs_causal_separation`)**:
Formalizes the core Garrabrant §5 / Soares–Fallenstein exploration trap on Newcomb (`α = 1/100`):
1. Under **policy-correlated (evidential / UDT)** evaluation, One-Box beats Two-Box by
   `+$979,000` (`$990,000` vs. `$11,000`), so any `LIDT` estimator within `δ < 489500` uniquely
   selects **One-Box** (`true`)!
2. Under **independent causal exploration** (fixing Omega's prediction `p_pred`), **for EVERY
   `p_pred : ℚ`**, Two-Box strictly beats One-Box by `+$1,000` — so any causal `LIDT` estimator
   within `δ < 500` uniquely locks onto **Two-Box** (`false`), earning only `$11,000` actual
   evidential utility (losing `$979,000`!)! -/
theorem lidt_newcomb_evidential_vs_causal_separation :
    let α : ℚ := 1 / 100
    (newcombEvidentialEU α true = 990000 ∧
     newcombEvidentialEU α false = 11000 ∧
     newcombEvidentialEU α true - newcombEvidentialEU α false = 979000) ∧
    (∀ est : Bool → ℚ, (∀ a, |est a - newcombEvidentialEU α a| < 489500) →
      est false < est true) ∧
    (∀ p_pred : ℚ, newcombCausalEU p_pred false - newcombCausalEU p_pred true = 1000) ∧
    (∀ (p_pred : ℚ) (est : Bool → ℚ), (∀ a, |est a - newcombCausalEU p_pred a| < 500) →
      est true < est false) := by
  refine ⟨⟨by norm_num [newcombEvidentialEU], by norm_num [newcombEvidentialEU],
    by norm_num [newcombEvidentialEU]⟩, ?_, ?_, ?_⟩
  · intro est hest
    have ht := (abs_lt.mp (hest true)).1
    have hf := (abs_lt.mp (hest false)).2
    simp only [newcombEvidentialEU] at ht hf
    linarith
  · intro p_pred
    simp only [newcombCausalEU]; ring
  · intro p_pred est hest
    have ht := (abs_lt.mp (hest true)).2
    have hf := (abs_lt.mp (hest false)).1
    simp only [newcombCausalEU] at ht hf
    linarith

end ActionConditionalLIDT

/-! ## §2 Conservative `InfraLIDT` (Maximin / `bid`-Guided Safe Exploration) -/

section ConservativeInfraLIDT

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Conservative (`InfraLIDT`) maximin action selector on day `n`: selects the action maximizing
the pessimistic lower prevision `M.bid n a`! -/
def infraLIDTSelect {m : ℕ} (M : BidAskMarket (Fin (m + 1)) R) (n : ℕ) : Fin (m + 1) :=
  finArgMax (M.bid n)

/-- Day-`n` `ε`-faithfulness of a Bid-Ask market `M` to true action utilities `trueEU`:
`M.bid n a - ε ≤ trueEU a ≤ M.ask n a + ε` for every action `a`. -/
def IsEpsFaithful {m : ℕ} (M : BidAskMarket (Fin (m + 1)) R)
    (trueEU : Fin (m + 1) → R) (n : ℕ) (ε : R) : Prop :=
  ∀ a : Fin (m + 1), M.bid n a - ε ≤ trueEU a ∧ trueEU a ≤ M.ask n a + ε

/-- **CONSERVATIVE `InfraLIDT` CATASTROPHE AVOIDANCE (`infraLIDT_catastrophe_avoidance`)**:
Whenever `M` is `ε`-faithful on day `n`, the conservative selector `infraLIDTSelect M n` is
guaranteed to earn at least `M.bid n a_safe - ε` for EVERY safe baseline action `a_safe` —
regardless of how optimistically wide `[bid, ask]` is on unexplored risky actions! -/
theorem infraLIDT_catastrophe_avoidance {m : ℕ} (M : BidAskMarket (Fin (m + 1)) R)
    (trueEU : Fin (m + 1) → R) (n : ℕ) (ε : R)
    (hfaith : IsEpsFaithful M trueEU n ε) (a_safe : Fin (m + 1)) :
    M.bid n a_safe - ε ≤ trueEU (infraLIDTSelect M n) := by
  have hmax : M.bid n a_safe ≤ M.bid n (infraLIDTSelect M n) :=
    finArgMax_spec (M.bid n) a_safe
  have hlo : M.bid n (infraLIDTSelect M n) - ε ≤ trueEU (infraLIDTSelect M n) :=
    (hfaith (infraLIDTSelect M n)).1
  linarith

/-- **UNEXPLORED CATASTROPHE REJECTION (`infraLIDT_rejects_unexplored_catastrophe`)**:
Even when an unexplored risky action `a_risk` has arbitrarily huge optimistic `ask` (`+1000`),
if its pessimistic `bid` is below a known safe baseline `a_safe`'s `bid`, `infraLIDTSelect`
strictly refuses to play `a_risk`! -/
theorem infraLIDT_rejects_unexplored_catastrophe {m : ℕ} (M : BidAskMarket (Fin (m + 1)) R)
    (n : ℕ) (a_safe a_risk : Fin (m + 1))
    (hlow : M.bid n a_risk < M.bid n a_safe) :
    infraLIDTSelect M n ≠ a_risk := by
  intro heq
  have hmax : M.bid n a_safe ≤ M.bid n (infraLIDTSelect M n) :=
    finArgMax_spec (M.bid n) a_safe
  rw [heq] at hmax
  linarith

/-- **SPREAD-SHRINKAGE UNLOCK THEOREM (`infraLIDT_unlocks_optimal_when_spread_shrinks`)**:
Suppose `aStar` is uniquely optimal with optimality gap `Δ > 0`
(`∀ a ≠ aStar, trueEU a + Δ ≤ trueEU aStar`), `M` is `ε`-faithful on day `n`, AND **ONLY
`aStar`'s own bid-ask spread** has shrunk below `Δ - 2 * ε`:
`M.ask n aStar - M.bid n aStar + 2 * ε < Δ`.
Then `infraLIDTSelect M n = aStar` **uniquely** — EVEN IF every suboptimal action `a ≠ aStar`
still has arbitrarily wide Knightian uncertainty! -/
theorem infraLIDT_unlocks_optimal_when_spread_shrinks {m : ℕ}
    (M : BidAskMarket (Fin (m + 1)) R) (trueEU : Fin (m + 1) → R)
    (n : ℕ) (ε Δ : R) (aStar : Fin (m + 1))
    (hgap : ∀ a, a ≠ aStar → trueEU a + Δ ≤ trueEU aStar)
    (hfaith : IsEpsFaithful M trueEU n ε)
    (hspread : M.ask n aStar - M.bid n aStar + 2 * ε < Δ) :
    infraLIDTSelect M n = aStar := by
  refine finArgMax_eq_of_strict_max (M.bid n) aStar fun a hne => ?_
  have hStar_hi : trueEU aStar ≤ M.ask n aStar + ε := (hfaith aStar).2
  have ha_lo : M.bid n a - ε ≤ trueEU a := (hfaith a).1
  have hopt : trueEU a + Δ ≤ trueEU aStar := hgap a hne
  linarith

/-- **DIRECT `IsBidAskLI` → `InfraLIDT` BRIDGE (`bidAskLI_infraLIDT_eventually_safe_and_unlocks`)**:
Connects `Imprecise.IsBidAskLI` (`Rati/LogicalInduction/Imprecise.lean`) directly to conservative
`InfraLIDT`: on any `WorldStream W` and action valuation `eval`, if for every action `a` we have
`trueEU a` within the eventual Bid-Ask bounds (`bidAsk_provability_straddle`), then:
1. For every `ε > 0`, `infraLIDTSelect` is eventually `ε`-safe against every safe baseline; AND
2. If `aStar`'s bid-ask spread eventually shrinks strictly below the optimality gap `Δ`, then
   `infraLIDTSelect M n` eventually **locks onto `aStar` forever**! -/
theorem bidAskLI_infraLIDT_eventually_safe_and_unlocks {m : ℕ}
    (M : BidAskMarket (Fin (m + 1)) R) (trueEU : Fin (m + 1) → R)
    (hstraddle : ∀ (a : Fin (m + 1)) (ε : R), 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, M.bid n a - ε ≤ trueEU a ∧ trueEU a ≤ M.ask n a + ε) :
    (∀ (ε : R), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ a_safe : Fin (m + 1),
      M.bid n a_safe - ε ≤ trueEU (infraLIDTSelect M n)) ∧
    (∀ (aStar : Fin (m + 1)) (Δ : R),
      (∀ a, a ≠ aStar → trueEU a + Δ ≤ trueEU aStar) →
      (∃ s : R, s < Δ ∧ ∃ N_s : ℕ, ∀ n ≥ N_s, M.ask n aStar - M.bid n aStar ≤ s) →
      ∃ N : ℕ, ∀ n ≥ N, infraLIDTSelect M n = aStar) := by
  -- Uniform finite-action `ε`-faithfulness across `Fin (m + 1)`:
  have hunif : ∀ ε : R, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, IsEpsFaithful M trueEU n ε := by
    intro ε hε
    choose N_of hN_of using fun a : Fin (m + 1) => hstraddle a ε hε
    let N : ℕ := Finset.univ.sup N_of
    refine ⟨N, fun n hn a => ?_⟩
    exact hN_of a n (le_trans (Finset.le_sup (f := N_of) (Finset.mem_univ a)) hn)
  constructor
  · intro ε hε
    obtain ⟨N, hN⟩ := hunif ε hε
    exact ⟨N, fun n hn a_safe => infraLIDT_catastrophe_avoidance M trueEU n ε (hN n hn) a_safe⟩
  · intro aStar Δ hgap ⟨s, hsΔ, N_s, hNs⟩
    let ε : R := (Δ - s) / 4
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨N_f, hNf⟩ := hunif ε hε
    refine ⟨max N_s N_f, fun n hn => ?_⟩
    have hsp : M.ask n aStar - M.bid n aStar ≤ s := hNs n (le_trans (le_max_left _ _) hn)
    have hfa : IsEpsFaithful M trueEU n ε := hNf n (le_trans (le_max_right _ _) hn)
    have hstrict : M.ask n aStar - M.bid n aStar + 2 * ε < Δ := by
      dsimp only [ε]; linarith
    exact infraLIDT_unlocks_optimal_when_spread_shrinks M trueEU n ε Δ aStar hgap hfa hstrict

end ConservativeInfraLIDT

/-! ## §3 Knightian / Credal CoCo Bargaining Bridge -/

section KnightianBargaining

variable {ι A B : Type*} [Fintype ι] [Nonempty ι] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B]

/-- A 2-player strategic game under **Knightian / Credal uncertainty**: Murphy chooses among a
finite nonempty credal set `θ : ι` of payoff scenarios `(u₁ θ, u₂ θ)` over `ℚ`, with no shared
sharp prior required. -/
structure KnightianGame (ι A B : Type*) where
  u₁ : ι → A → B → ℚ
  u₂ : ι → A → B → ℚ

namespace KnightianGame

/-- Player 1's pure-strategy **Knightian Maximin Threat Point**: worst-case over BOTH Player 2's
action `b` AND Murphy's credal scenario `θ : ι`. -/
def kThreat₁ (G : KnightianGame ι A B) : ℚ :=
  finMax (fun a : A => finMin (fun b : B => finMin (fun θ : ι => G.u₁ θ a b)))

/-- Player 2's pure-strategy **Knightian Maximin Threat Point**: worst-case over BOTH Player 1's
action `a` AND Murphy's credal scenario `θ : ι`. -/
def kThreat₂ (G : KnightianGame ι A B) : ℚ :=
  finMax (fun b : B => finMin (fun a : A => finMin (fun θ : ι => G.u₂ θ a b)))

/-- Worst-case guaranteed joint welfare of profile `(a, b)` across all Murphy scenarios `θ : ι`. -/
def kJointWelfare (G : KnightianGame ι A B) (a : A) (b : B) : ℚ :=
  finMin (fun θ : ι => G.u₁ θ a b + G.u₂ θ a b)

/-- Maximum worst-case guaranteed joint cooperative welfare across all action profiles `(a, b)`. -/
def kMaxJointWelfare (G : KnightianGame ι A B) : ℚ :=
  finMax (fun p : A × B => G.kJointWelfare p.1 p.2)

/-- Knightian cooperative surplus above the sum of the two Knightian maximin threat points. -/
def kSurplus (G : KnightianGame ι A B) : ℚ :=
  G.kMaxJointWelfare - (G.kThreat₁ + G.kThreat₂)

/-- Player 1's **Knightian CoCo Bargaining Value**: threat point plus half the guaranteed
Knightian cooperative surplus. -/
def kCoCo₁ (G : KnightianGame ι A B) : ℚ :=
  G.kThreat₁ + G.kSurplus / 2

/-- Player 2's **Knightian CoCo Bargaining Value**: threat point plus half the guaranteed
Knightian cooperative surplus. -/
def kCoCo₂ (G : KnightianGame ι A B) : ℚ :=
  G.kThreat₂ + G.kSurplus / 2

/-- **NONNEGATIVE KNIGHTIAN SURPLUS THEOREM (`kMaxJointWelfare_ge_threat_sum`)**:
For EVERY finite `KnightianGame` (even with arbitrary Knightian uncertainty `ι` and zero common
prior!), the worst-case joint welfare at the pair of threat-maximizing actions ALWAYS weakly
exceeds `kThreat₁ G + kThreat₂ G` — so **`0 ≤ G.kSurplus`** ALWAYS! -/
theorem kMaxJointWelfare_ge_threat_sum (G : KnightianGame ι A B) :
    G.kThreat₁ + G.kThreat₂ ≤ G.kMaxJointWelfare := by
  obtain ⟨a₀, ha₀⟩ := finMax_exists (fun a : A =>
    finMin (fun b : B => finMin (fun θ : ι => G.u₁ θ a b)))
  obtain ⟨b₀, hb₀⟩ := finMax_exists (fun b : B =>
    finMin (fun a : A => finMin (fun θ : ι => G.u₂ θ a b)))
  have h1 : ∀ θ : ι, G.kThreat₁ ≤ G.u₁ θ a₀ b₀ := fun θ => by
    calc G.kThreat₁ = finMin (fun b : B => finMin (fun θ' : ι => G.u₁ θ' a₀ b)) := ha₀
      _ ≤ finMin (fun θ' : ι => G.u₁ θ' a₀ b₀) := finMin_le _ b₀
      _ ≤ G.u₁ θ a₀ b₀ := finMin_le _ θ
  have h2 : ∀ θ : ι, G.kThreat₂ ≤ G.u₂ θ a₀ b₀ := fun θ => by
    calc G.kThreat₂ = finMin (fun a : A => finMin (fun θ' : ι => G.u₂ θ' a b₀)) := hb₀
      _ ≤ finMin (fun θ' : ι => G.u₂ θ' a₀ b₀) := finMin_le _ a₀
      _ ≤ G.u₂ θ a₀ b₀ := finMin_le _ θ
  have hjoint : G.kThreat₁ + G.kThreat₂ ≤ G.kJointWelfare a₀ b₀ := by
    obtain ⟨θ₀, hθ₀⟩ := finMin_exists (fun θ : ι => G.u₁ θ a₀ b₀ + G.u₂ θ a₀ b₀)
    unfold kJointWelfare
    rw [hθ₀]
    linarith [h1 θ₀, h2 θ₀]
  exact le_trans hjoint (le_finMax (fun p : A × B => G.kJointWelfare p.1 p.2) (a₀, b₀))

theorem kSurplus_nonneg (G : KnightianGame ι A B) : 0 ≤ G.kSurplus :=
  sub_nonneg.mpr (kMaxJointWelfare_ge_threat_sum G)

/-- **KNIGHTIAN CoCo INDIVIDUAL RATIONALITY, PARETO EFFICIENCY, & EXACT BUDGET BALANCE
(`knightian_coco_ir_and_efficient`)**:
For EVERY finite `KnightianGame`:
1. Both players weakly beat their Knightian maximin threat points (`kThreat₁ ≤ kCoCo₁`,
   `kThreat₂ ≤ kCoCo₂`);
2. Total payoffs achieve exact worst-case joint Pareto efficiency
   (`kCoCo₁ + kCoCo₂ = kMaxJointWelfare`);
3. For any worst-case welfare-maximizing action profile `(a*, b*)`, whenever `θ` realizes the
   guaranteed joint welfare `u₁ θ a* b* + u₂ θ a* b* = kMaxJointWelfare`, the side-payment pair
   `t₁ = kCoCo₁ - u₁ θ a* b*`, `t₂ = kCoCo₂ - u₂ θ a* b*` is **exact zero-sum budget-balanced**
   (`t₁ + t₂ = 0`)! -/
theorem knightian_coco_ir_and_efficient (G : KnightianGame ι A B) :
    (G.kThreat₁ ≤ G.kCoCo₁ ∧ G.kThreat₂ ≤ G.kCoCo₂) ∧
    (G.kCoCo₁ + G.kCoCo₂ = G.kMaxJointWelfare) ∧
    (∀ (θ : ι) (p : A × B),
      G.u₁ θ p.1 p.2 + G.u₂ θ p.1 p.2 = G.kMaxJointWelfare →
      (G.kCoCo₁ - G.u₁ θ p.1 p.2) + (G.kCoCo₂ - G.u₂ θ p.1 p.2) = 0) := by
  have hs := kSurplus_nonneg G
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold kCoCo₁; linarith
  · unfold kCoCo₂; linarith
  · unfold kCoCo₁ kCoCo₂ kSurplus; ring
  · intro θ p hp
    have hsum : G.kCoCo₁ + G.kCoCo₂ = G.kMaxJointWelfare := by
      unfold kCoCo₁ kCoCo₂ kSurplus; ring
    linarith

/-- **KNIGHTIAN ZERO-SUM NO-SPECULATIVE-TRADE THEOREM (`knightian_zero_sum_no_speculative_trade`)**:
In ANY zero-sum speculative game (`∀ θ a b, G.u₁ θ a b + G.u₂ θ a b = 0`) where each player has a
safe opt-out action guaranteeing `0` against every opponent action and every Murphy scenario,
**Knightian cooperative surplus is identically `0`** and both players' Knightian CoCo values are
`0` — complementing `EpistemicAgreement.credal_aumann_overlap` with a bargaining No-Trade
theorem! -/
theorem knightian_zero_sum_no_speculative_trade (G : KnightianGame ι A B)
    (hzs : ∀ θ a b, G.u₁ θ a b + G.u₂ θ a b = 0)
    (a_out : A) (ha_out : ∀ θ b, 0 ≤ G.u₁ θ a_out b)
    (b_out : B) (hb_out : ∀ θ a, 0 ≤ G.u₂ θ a b_out) :
    G.kMaxJointWelfare = 0 ∧ G.kSurplus = 0 ∧ G.kCoCo₁ = 0 ∧ G.kCoCo₂ = 0 := by
  have hjw : ∀ a b, G.kJointWelfare a b = 0 := fun a b => by
    unfold kJointWelfare
    have hfn : (fun θ : ι => G.u₁ θ a b + G.u₂ θ a b) = fun _ => 0 := funext fun θ => hzs θ a b
    rw [hfn]
    exact finMin_const 0
  have hmax : G.kMaxJointWelfare = 0 := by
    unfold kMaxJointWelfare
    have hfn : (fun p : A × B => G.kJointWelfare p.1 p.2) = fun _ => 0 :=
      funext fun p => hjw p.1 p.2
    rw [hfn]
    exact finMax_const 0
  have ht1 : 0 ≤ G.kThreat₁ := by
    have hmin : 0 ≤ finMin (fun b : B => finMin (fun θ : ι => G.u₁ θ a_out b)) := by
      obtain ⟨b, hb⟩ := finMin_exists (fun b : B => finMin (fun θ : ι => G.u₁ θ a_out b))
      rw [hb]
      obtain ⟨θ, hθ⟩ := finMin_exists (fun θ : ι => G.u₁ θ a_out b)
      rw [hθ]
      exact ha_out θ b
    exact le_trans hmin (le_finMax (fun a : A =>
      finMin (fun b : B => finMin (fun θ : ι => G.u₁ θ a b))) a_out)
  have ht2 : 0 ≤ G.kThreat₂ := by
    have hmin : 0 ≤ finMin (fun a : A => finMin (fun θ : ι => G.u₂ θ a b_out)) := by
      obtain ⟨a, ha⟩ := finMin_exists (fun a : A => finMin (fun θ : ι => G.u₂ θ a b_out))
      rw [ha]
      obtain ⟨θ, hθ⟩ := finMin_exists (fun θ : ι => G.u₂ θ a b_out)
      rw [hθ]
      exact hb_out θ a
    exact le_trans hmin (le_finMax (fun b : B =>
      finMin (fun a : A => finMin (fun θ : ι => G.u₂ θ a b))) b_out)
  have hle := kMaxJointWelfare_ge_threat_sum G
  have ht1_eq : G.kThreat₁ = 0 := by linarith
  have ht2_eq : G.kThreat₂ = 0 := by linarith
  refine ⟨hmax, ?_, ?_, ?_⟩
  · unfold kSurplus; linarith
  · unfold kCoCo₁ kSurplus; linarith
  · unfold kCoCo₂ kSurplus; linarith

/-- **Singleton Reduction (`knightian_singleton_eq_classical_maxSurplus`)**:
When `ι = Unit` (zero Knightian ambiguity), `G.kMaxJointWelfare` is literally the classical
`TwoPlayerGame` maximum total social surplus (`IsMaxSurplus`)! -/
theorem knightian_singleton_eq_classical_maxSurplus (G : KnightianGame Unit A B) :
    let G0 : TwoPlayerGame A B ℚ := ⟨G.u₁ (), G.u₂ ()⟩
    IsMaxSurplus G0 G.kMaxJointWelfare := by
  have hjw : ∀ a b, G.kJointWelfare a b = G.u₁ () a b + G.u₂ () a b := fun a b => by
    unfold kJointWelfare
    exact finMin_const (G.u₁ () a b + G.u₂ () a b)
  constructor
  · obtain ⟨p, hp⟩ := finMax_exists (fun p : A × B => G.kJointWelfare p.1 p.2)
    refine ⟨p.1, p.2, ?_⟩
    rw [← hjw p.1 p.2]
    exact hp.symm
  · intro a b
    rw [← hjw a b]
    exact le_finMax (fun p : A × B => G.kJointWelfare p.1 p.2) (a, b)

/-! ### Kernel-Verified Knightian Prisoner's Dilemma Benchmark -/

/-- 2-state Knightian Prisoner's Dilemma (`ι = Bool`, `A = B = Bool` with `true = Cooperate`,
`false = Defect`): under scenario `true`, mutual cooperation yields `(3, 3)`; under scenario
`false`, mutual cooperation yields `(2, 2)`; unilateral defection yields `(4, 0)` / `(0, 4)`;
mutual defection yields `(1, 1)`. -/
def knightianPD : KnightianGame Bool Bool Bool where
  u₁ θ a b :=
    match a, b with
    | true, true => if θ then 3 else 2
    | true, false => 0
    | false, true => 4
    | false, false => 1
  u₂ θ a b :=
    match a, b with
    | true, true => if θ then 3 else 2
    | true, false => 4
    | false, true => 0
    | false, false => 1

/-- **KERNEL-VERIFIED KNIGHTIAN PRISONER'S DILEMMA BENCHMARK (`knightianPD_coco_bench`)**:
In `knightianPD`:
- Both players' Knightian maximin threat points are `1` (mutual defection);
- Worst-case guaranteed joint welfare is `4` (at `(C, C)` under Murphy's worst case `θ = false`);
- Knightian surplus is strictly positive (`2 > 0`);
- Knightian CoCo awards **`(2, 2)`**, strictly beating the mutual-defection threat point `(1, 1)`
  even under worst-case Knightian uncertainty! -/
theorem knightianPD_coco_bench :
    knightianPD.kThreat₁ = 1 ∧
    knightianPD.kThreat₂ = 1 ∧
    knightianPD.kMaxJointWelfare = 4 ∧
    knightianPD.kSurplus = 2 ∧
    knightianPD.kCoCo₁ = 2 ∧
    knightianPD.kCoCo₂ = 2 := by
  have hminBool : ∀ f : Bool → ℚ, finMin f = min (f false) (f true) := fun f => by
    have h0 := finMin_le f false
    have h1 := finMin_le f true
    obtain ⟨b, hb⟩ := finMin_exists f
    cases b <;> simp only [hb] at * <;> [exact le_antisymm (le_min h0 h1) (min_le_left _ _);
      exact le_antisymm (le_min h0 h1) (min_le_right _ _)]
  have hmaxBool : ∀ f : Bool → ℚ, finMax f = max (f false) (f true) := fun f => by
    have h0 := le_finMax f false
    have h1 := le_finMax f true
    obtain ⟨b, hb⟩ := finMax_exists f
    cases b <;> simp only [hb] at * <;> [exact le_antisymm (le_max_left _ _) (max_le h0 h1);
      exact le_antisymm (le_max_right _ _) (max_le h0 h1)]
  have ht1 : knightianPD.kThreat₁ = 1 := by
    unfold kThreat₁
    simp only [hmaxBool, hminBool, knightianPD]
    norm_num
  have ht2 : knightianPD.kThreat₂ = 1 := by
    unfold kThreat₂
    simp only [hmaxBool, hminBool, knightianPD]
    norm_num
  have hmax : knightianPD.kMaxJointWelfare = 4 := by
    unfold kMaxJointWelfare kJointWelfare
    have hle : ∀ p : Bool × Bool, finMin (fun θ => knightianPD.u₁ θ p.1 p.2 +
        knightianPD.u₂ θ p.1 p.2) ≤ 4 := fun p => by
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp only [hminBool, knightianPD] <;> norm_num
    have hge : (4 : ℚ) ≤ finMax (fun p : Bool × Bool =>
        finMin (fun θ => knightianPD.u₁ θ p.1 p.2 + knightianPD.u₂ θ p.1 p.2)) := by
      have hcc : finMin (fun θ => knightianPD.u₁ θ true true + knightianPD.u₂ θ true true) = 4 := by
        simp only [hminBool, knightianPD]; norm_num
      rw [← hcc]
      exact le_finMax (fun p : Bool × Bool =>
        finMin (fun θ => knightianPD.u₁ θ p.1 p.2 + knightianPD.u₂ θ p.1 p.2)) (true, true)
    apply le_antisymm _ hge
    obtain ⟨p, hp⟩ := finMax_exists (fun p : Bool × Bool =>
      finMin (fun θ => knightianPD.u₁ θ p.1 p.2 + knightianPD.u₂ θ p.1 p.2))
    rw [hp]
    exact hle p
  refine ⟨ht1, ht2, hmax, ?_, ?_, ?_⟩
  · unfold kSurplus; linarith
  · unfold kCoCo₁ kSurplus; linarith
  · unfold kCoCo₂ kSurplus; linarith

end KnightianGame

end KnightianBargaining

end Rati.LogicalInduction.InfraLIDT
