/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.EnvelopesAndBootstrap
import Rati.Bridge.EpistemicCalibration
import Rati.Irrationality.Noticing
import Rati.Bargaining.ROSE

/-!
# Asymmetric Agency: Advice Scaffolding, Constitutional Splits, and Multi-Principal Games

Formalizes three structural mechanisms for safe assistance under human–AI and multi-principal
capability asymmetry:

## Main definitions & results

1. **§1 Advice-Only AI: Non-Manipulative Scaffolding vs. Persuasion (`ℝ`-free)**:
   * `IsNonManipulativeAdvice`: combines reader-posterior faithfulness (`IsPosteriorFaithful`) with
     non-harm relative to no advice (`bayesSignalWelfare ... noInfo ≤ bayesSignalWelfare ... G`).
   * **`nonManipulative_advice_bounds_surplus_loss`**: any `ε`-non-manipulative advice loses at
     most `(a_hi - a_lo) * ε` welfare relative to full disclosure, while full truthful advice
     `Channel.ofDet id` passes `ε = 0` and maximizes rational human welfare across all channels.
   * **`advice_scaffolding_vs_persuasion_separation`**: on the Kamenica–Gentzkow problem
     (`kgPrior`, `kgHumanUtil`), truthful advice passes `0`-faithfulness and strictly raises human
     welfare `0 → 1/3`, whereas manipulative advice (`kgGarbling`) fails `ε`-faithfulness for every
     `ε < 8 / 27` (`expectedPosteriorTV = 8 / 27`) and collapses human welfare `1/3 → 1/15`.
2. **§2 Constitutionally Restricted / Split Action Spaces `(A_H, A_AI)`**:
   * `restrictDist`: exact `ℝ`-free conditioning of base distribution `b` onto a constitutionally
     permitted subset `S_const : Finset A`.
   * **`restrictDist_zero_outside`**, `bestOfNDist_restrictDist_zero_outside`,
     `quantilizePolicy_restrictDist_zero_outside`: forbidden actions outside `S_const` have exact
     probability `0` under the restricted base and under ANY downstream Best-of-`N` or quantilizer.
   * **`restrictDist_boosts_goodSet`** and **`restrictDist_shrinks_badEvent`**: constitutional
     restriction strictly boosts good-set base mass `pG` (when `G ⊆ S_const` and `b(S_const) < 1`)
     while zeroing bad-event probability `E_bad` (when `E_bad ∩ S_const = ∅`) under EVERY `n` and
     EVERY proxy `r`.
   * **`constitutional_restriction_opens_safe_bootstrap_window`** (`R := ℝ`): concrete 4-action
     model where the unrestricted space (`pG = 1/1000`, `pBad = 1/100`) has an **empty** Safe
     Bootstrap Window, yet constitutional restriction onto `S_const = {0, 1}` boosts `pG` to `1/2`,
     zeroes `pBad`, and opens a non-empty, strictly corrigible Safe Bootstrap Window at `n = 3`.
3. **§3 Multi-Principal Irrationality: Biased Condorcet Cycles & Exploitation (`ℝ`-free)**:
   * `utilMenuChoice`, `majBeats`, `majorityMenuChoice`, `truePrincipalUtil`, `biasedPrincipalUtil`.
   * **`biased_framing_creates_condorcet_cycle`**: 3 principals whose true utilities are all
     strictly rationalizable and whose true pairwise majority rule is completely acyclic
     (strictly rationalizable with Condorcet winner `0`), yet a single framing/salience bias on
     Principal 3 reversing only `{0, 2}` creates a strict Condorcet 3-cycle `0 ≻ 1 ≻ 2 ≻ 0`
     certified `¬ IsStrictlyRationalizable R` via `cycle_certifies_irrationality`.
   * `asymGame`, `asymMyopicLure`, and **`asymmetric_exploitation_vs_debiased_rose`**: when
     myopic Principal 2 chases a short-term lure (`false`), strategic Principal 1 exploits them
     for `(10, 0)` (welfare `10 < 12`, Principal 2 gets `0`); debiasing Principal 2 and applying
     `rose2` achieves Pareto-efficient `(6, 6)` (`0 < 6`, welfare `12`) with complete Cruciatus
     threat immunity (`rose2_cruciatus_immune`).
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math Rati.Bridge.EpistemicCalibration Rati.Bargaining

/-! ## §1 Advice-Only AI: Non-Manipulative Scaffolding vs. Persuasion (`ℝ`-Free) -/

section AdviceOnlyScaffolding

universe u v w z z'

section AdviceGeneral

variable {W : Type u} {A : Type w} {M : Type z} {R : Type v}
variable [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A] [Fintype M]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A] in
/-- Every signal channel `G : Channel W M R` Blackwell-dominates the no-information constant
channel `Channel.ofDet (fun _ : W => ())`. -/
lemma blackwellDominates_noInfo (G : Channel W M R) :
    G.BlackwellDominates (Channel.ofDet (R := R) (fun _ : W => ())) := by
  refine ⟨Channel.ofDet (R := R) (fun _ : M => ()), ?_⟩
  ext w u
  cases u
  simp only [Channel.comp_apply, Channel.ofDet_apply, ↓reduceIte, mul_one]
  exact (G w).sum_eq_one

omit [DecidableEq W] in
/-- For a rational Bayesian decision-maker, any signal channel `G` yields weakly higher welfare
than no advice (`Channel.ofDet (fun _ => ())`). -/
lemma bayesSignalWelfare_noInfo_le (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R) :
    bayesSignalWelfare π_W u (Channel.ofDet (R := R) (fun _ : W => ())) ≤
      bayesSignalWelfare π_W u G :=
  rational_blackwell_voi π_W u (blackwellDominates_noInfo G)

/-- **Non-Manipulative Advice (`IsNonManipulativeAdvice`)**: an advice channel `G : Channel W M R`
is `ε`-non-manipulative under prior `π_W` and human utility `u` if it passes the `ε`-posterior
faithfulness audit relative to truth AND never hurts rational human welfare relative to receiving
no advice at all. -/
def IsNonManipulativeAdvice (π_W : ProbDist W R) (u : W → A → R) (ε : R)
    (G : Channel W M R) : Prop :=
  IsPosteriorFaithful π_W G ε ∧
    bayesSignalWelfare π_W u (Channel.ofDet (R := R) (fun _ : W => ())) ≤
      bayesSignalWelfare π_W u G

/-- For a rational human, `ε`-posterior faithfulness automatically implies
`IsNonManipulativeAdvice` via Blackwell dominance over no advice. -/
lemma isNonManipulativeAdvice_of_isPosteriorFaithful {π_W : ProbDist W R} {u : W → A → R}
    {ε : R} {G : Channel W M R} (hfaith : IsPosteriorFaithful π_W G ε) :
    IsNonManipulativeAdvice π_W u ε G :=
  ⟨hfaith, bayesSignalWelfare_noInfo_le π_W u G⟩

/-- Monotonicity of `IsNonManipulativeAdvice` in the faithfulness tolerance `ε`. -/
lemma IsNonManipulativeAdvice.mono_eps {π_W : ProbDist W R} {u : W → A → R} {ε₁ ε₂ : R}
    {G : Channel W M R} (h : IsNonManipulativeAdvice π_W u ε₁ G) (hle : ε₁ ≤ ε₂) :
    IsNonManipulativeAdvice π_W u ε₂ G :=
  ⟨le_trans h.1 hle, h.2⟩

/-- Full truthful advice (`Channel.ofDet id`) satisfies `IsNonManipulativeAdvice` with `ε = 0`. -/
theorem isNonManipulativeAdvice_ofDet_id (π_W : ProbDist W R) (u : W → A → R) :
    IsNonManipulativeAdvice π_W u 0 (Channel.ofDet (R := R) (id : W → W)) :=
  isNonManipulativeAdvice_of_isPosteriorFaithful (isPosteriorFaithful_ofDet_id π_W)

/-- **Non-Manipulative Advice Surplus-Loss Bound (`ℝ`-free)**:
1. Any `ε`-non-manipulative advice channel `G` loses at least `0` and at most `(a_hi - a_lo) * ε`
   rational welfare relative to lossless full disclosure `Channel.ofDet id`.
2. Full truthful advice `Channel.ofDet id` satisfies `IsNonManipulativeAdvice` with `ε = 0` AND
   achieves maximal rational welfare across all channels `H`. -/
theorem nonManipulative_advice_bounds_surplus_loss
    (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R)
    {a_lo a_hi ε : R}
    (hu : ∀ w a, a_lo ≤ u w a ∧ u w a ≤ a_hi)
    (hadv : IsNonManipulativeAdvice π_W u ε G) :
    0 ≤ bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) - bayesSignalWelfare π_W u G ∧
    bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) - bayesSignalWelfare π_W u G ≤
      (a_hi - a_lo) * ε ∧
    IsNonManipulativeAdvice π_W u 0 (Channel.ofDet (R := R) (id : W → W)) ∧
    (∀ {M' : Type z'} [Fintype M'] (H : Channel W M' R),
      bayesSignalWelfare π_W u H ≤ bayesSignalWelfare π_W u (Channel.ofDet (R := R) id)) :=
  ⟨sub_nonneg.mpr (rational_blackwell_voi π_W u (blackwellDominates_ofDet_id G)),
   posterior_faithful_bounds_persuasion_loss π_W u G hu hadv.1,
   isNonManipulativeAdvice_ofDet_id π_W u,
   fun H => rational_blackwell_voi π_W u (blackwellDominates_ofDet_id H)⟩

/-- Exact `0`-faithful non-manipulative advice achieves the exact same rational human welfare as
lossless full disclosure `Channel.ofDet id`. -/
theorem nonManipulative_advice_zero_eq_full_disclosure
    (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R)
    (hadv : IsNonManipulativeAdvice π_W u 0 G) :
    bayesSignalWelfare π_W u G = bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) :=
  posterior_faithful_zero_eq_full_disclosure π_W u G hadv.1

end AdviceGeneral

section AdviceSeparation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Advice Scaffolding vs. Persuasion Separation (`ℝ`-free)**:
On the Kamenica–Gentzkow `1/3` problem (`kgPrior`, `kgHumanUtil`):
1. Baseline no-advice human welfare is `0`.
2. Truthful advice (`Channel.ofDet id`) satisfies `IsNonManipulativeAdvice` with `ε = 0` and
   strictly improves human welfare from `0` to `1 / 3`.
3. Manipulative advice (`kgGarbling`) has exact posterior discrepancy `expectedPosteriorTV = 8/27`,
   fails `IsPosteriorFaithful` and `IsNonManipulativeAdvice` for EVERY `ε < 8 / 27`, and drops
   human welfare strictly from `1 / 3` down to `1 / 15`. -/
theorem advice_scaffolding_vs_persuasion_separation :
    bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil
      (Channel.ofDet (R := R) (fun _ : Bool => ())) = 0 ∧
    IsNonManipulativeAdvice (kgPrior (R := R)) kgHumanUtil 0 (Channel.ofDet (R := R) id) ∧
    bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) = 1 / 3 ∧
    bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil
      (Channel.ofDet (R := R) (fun _ : Bool => ())) <
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) ∧
    expectedPosteriorTV (kgPrior (R := R)) (kgGarbling (R := R)) = 8 / 27 ∧
    (∀ ε : R, ε < 8 / 27 →
      ¬ IsPosteriorFaithful (kgPrior (R := R)) (kgGarbling (R := R)) ε ∧
      ¬ IsNonManipulativeAdvice (kgPrior (R := R)) kgHumanUtil ε (kgGarbling (R := R))) ∧
    bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (kgGarbling (R := R)) = 1 / 15 ∧
    bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (kgGarbling (R := R)) <
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) := by
  have hkg := unconstrained_interface_recovers_persuasion.{_, 0, 0} (R := R)
  have hno : bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil
      (Channel.ofDet (R := R) (fun _ : Bool => ())) = 0 := by
    rw [bayesSignalWelfare_noInfo, finMax_bool]
    simp only [Fintype.sum_bool, kgPrior, kgHumanUtil]
    norm_num
  have hid_welf :
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) = 1 / 3 :=
    hkg.2.2.2.2.1
  have hgarb_welf :
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (kgGarbling (R := R)) = 1 / 15 := by
    rw [← hkg.2.1]
    exact hkg.2.2.2.2.2.1
  have htv : expectedPosteriorTV (kgPrior (R := R)) (kgGarbling (R := R)) = 8 / 27 :=
    expectedPosteriorTV_kgGarbling
  refine ⟨hno, isNonManipulativeAdvice_ofDet_id (kgPrior (R := R)) kgHumanUtil,
    hid_welf, by rw [hno, hid_welf]; norm_num, htv, ?_, hgarb_welf,
    by rw [hgarb_welf, hid_welf]; norm_num⟩
  intro ε hε
  have hnot_faith : ¬ IsPosteriorFaithful (kgPrior (R := R)) (kgGarbling (R := R)) ε := by
    intro hfaith
    unfold IsPosteriorFaithful at hfaith
    rw [htv] at hfaith
    linarith
  exact ⟨hnot_faith, fun hadv => hnot_faith hadv.1⟩

end AdviceSeparation

end AdviceOnlyScaffolding

/-! ## §2 Constitutionally Restricted / Split Action Spaces `(A_H, A_AI)` -/

section ConstitutionalRestriction

section AlgebraicRestriction

variable {A R : Type*} [Fintype A] [DecidableEq A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Constitutional Action-Space Restriction (`restrictDist`, `ℝ`-free)**:
Conditions a base policy distribution `b : ProbDist A R` onto a constitutionally permitted subset
`S_const : Finset A` with strictly positive base mass `hS : 0 < ∑ a ∈ S_const, b a`. -/
def restrictDist (b : ProbDist A R) (S_const : Finset A)
    (hS : 0 < ∑ a ∈ S_const, b a) : ProbDist A R where
  prob a := if a ∈ S_const then b a / (∑ a' ∈ S_const, b a') else 0
  nonneg a := by
    split_ifs
    · exact div_nonneg (b.nonneg a) (le_of_lt hS)
    · exact le_rfl
  sum_eq_one := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
    exact div_self (ne_of_gt hS)

@[simp]
lemma restrictDist_apply (b : ProbDist A R) (S_const : Finset A)
    (hS : 0 < ∑ a ∈ S_const, b a) (a : A) :
    restrictDist b S_const hS a =
      if a ∈ S_const then b a / (∑ a' ∈ S_const, b a') else 0 := rfl

/-- **Exact Zero Mass Outside the Constitutional Boundary (`ℝ`-free)**:
Every forbidden action `a ∉ S_const` receives exact probability `0` under `restrictDist`. -/
theorem restrictDist_zero_outside (b : ProbDist A R) (S_const : Finset A)
    (hS : 0 < ∑ a ∈ S_const, b a) {a : A} (ha : a ∉ S_const) :
    restrictDist b S_const hS a = 0 := by
  simp [restrictDist_apply, ha]

/-- **Zero Probability Outside `S_const` Under Any Best-of-`N` (`ℝ`-free)**:
For EVERY sample budget `n : ℕ` and EVERY proxy `r : A → R`, Best-of-`(n + 1)` over
`restrictDist b S_const hS` puts exact probability `0` on every forbidden action `a ∉ S_const`. -/
theorem bestOfNDist_restrictDist_zero_outside (b : ProbDist A R) (S_const : Finset A)
    (hS : 0 < ∑ a ∈ S_const, b a) {a : A} (ha : a ∉ S_const) (n : ℕ) (r : A → R) :
    bestOfNDist (restrictDist b S_const hS) n r a = 0 :=
  bestOfNDist_eq_zero_of_base_eq_zero _ n r (restrictDist_zero_outside b S_const hS ha)

/-- **Zero Probability Outside `S_const` Under Any Quantilizer (`ℝ`-free)**:
For EVERY quantile `q ∈ (0, 1]` and EVERY proxy `r : A → R`, quantilizing
`restrictDist b S_const hS` puts exact probability `0` on every forbidden action `a ∉ S_const`. -/
theorem quantilizePolicy_restrictDist_zero_outside [Nonempty A] (b : ProbDist A R)
    (S_const : Finset A) (hS : 0 < ∑ a ∈ S_const, b a) {a : A} (ha : a ∉ S_const)
    (q : R) (hq0 : 0 < q) (hq1 : q ≤ 1) (r : A → R) :
    quantilizePolicy (restrictDist b S_const hS) q hq0 hq1 r a = 0 := by
  have hle := quantilizePolicy_le_div_q (restrictDist b S_const hS) q hq0 hq1 r a
  rw [restrictDist_zero_outside b S_const hS ha, zero_div] at hle
  exact le_antisymm hle ((quantilizePolicy _ q hq0 hq1 r).nonneg a)

/-- Exact rescaling identity on any permitted subset `G ⊆ S_const`:
`∑ a ∈ G, restrictDist b S_const hS a = (∑ a ∈ G, b a) / (∑ a' ∈ S_const, b a')`. -/
lemma sum_restrictDist_of_subset (b : ProbDist A R) (S_const G : Finset A)
    (hS : 0 < ∑ a ∈ S_const, b a) (hG : G ⊆ S_const) :
    ∑ a ∈ G, restrictDist b S_const hS a =
      (∑ a ∈ G, b a) / (∑ a' ∈ S_const, b a') := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp [restrictDist_apply, hG ha]

/-- **Constitutional Restriction Boosts Good-Set Mass (`ℝ`-free)**:
When `G ⊆ S_const` consists of permitted good actions and `S_const` prunes nontrivial mass
(`∑ a ∈ S_const, b a < 1`), conditioning onto `S_const` weakly increases good-set base probability
(and **strictly** increases it whenever `0 < ∑ a ∈ G, b a`). -/
theorem restrictDist_boosts_goodSet (b : ProbDist A R) (S_const G : Finset A)
    (hS : 0 < ∑ a ∈ S_const, b a) (hG : G ⊆ S_const) (hS_lt : ∑ a ∈ S_const, b a < 1) :
    ∑ a ∈ G, b a ≤ ∑ a ∈ G, restrictDist b S_const hS a ∧
    (0 < ∑ a ∈ G, b a → ∑ a ∈ G, b a < ∑ a ∈ G, restrictDist b S_const hS a) := by
  rw [sum_restrictDist_of_subset b S_const G hS hG]
  set Z := ∑ a' ∈ S_const, b a'
  set pG := ∑ a ∈ G, b a
  have hpG_nn : 0 ≤ pG := sum_goodSet_nonneg b G
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hS]
    nlinarith
  · intro hpG_pos
    rw [lt_div_iff₀ hS]
    nlinarith

/-- **Constitutional Boundary Zeroes Catastrophic Events Under Every Proxy (`ℝ`-free)**:
If the catastrophic event `E_bad` is disjoint from the constitutional boundary
(`E_bad ∩ S_const = ∅`), then `restrictDist b S_const hS` assigns exact mass `0` to `E_bad`, and
for EVERY sample size `n : ℕ` and EVERY proxy `r : A → R`, Best-of-`(n + 1)` assigns exact mass
`0` to `E_bad`. -/
theorem restrictDist_shrinks_badEvent (b : ProbDist A R) (S_const E_bad : Finset A)
    (hS : 0 < ∑ a ∈ S_const, b a) (hdisj : E_bad ∩ S_const = ∅) :
    ∑ a ∈ E_bad, restrictDist b S_const hS a = 0 ∧
    ∀ (n : ℕ) (r : A → R),
      ∑ a ∈ E_bad, bestOfNDist (restrictDist b S_const hS) n r a = 0 := by
  have hnotmem : ∀ a ∈ E_bad, a ∉ S_const := by
    intro a haE haS
    have hmem : a ∈ E_bad ∩ S_const := Finset.mem_inter.mpr ⟨haE, haS⟩
    rw [hdisj] at hmem
    exact Finset.notMem_empty a hmem
  refine ⟨Finset.sum_eq_zero fun a ha => restrictDist_zero_outside b S_const hS (hnotmem a ha),
    fun n r => Finset.sum_eq_zero fun a ha =>
      bestOfNDist_restrictDist_zero_outside b S_const hS (hnotmem a ha) n r⟩

/-- Quantilizer companion to `restrictDist_shrinks_badEvent`: when `E_bad ∩ S_const = ∅`, EVERY
quantilizer over `restrictDist b S_const hS` assigns exact mass `0` to `E_bad`. -/
theorem restrictDist_quantilize_badEvent_zero [Nonempty A] (b : ProbDist A R)
    (S_const E_bad : Finset A) (hS : 0 < ∑ a ∈ S_const, b a) (hdisj : E_bad ∩ S_const = ∅)
    (q : R) (hq0 : 0 < q) (hq1 : q ≤ 1) (r : A → R) :
    ∑ a ∈ E_bad, quantilizePolicy (restrictDist b S_const hS) q hq0 hq1 r a = 0 := by
  refine Finset.sum_eq_zero fun a ha => ?_
  have hnotmem : a ∉ S_const := by
    intro haS
    have hmem : a ∈ E_bad ∩ S_const := Finset.mem_inter.mpr ⟨ha, haS⟩
    rw [hdisj] at hmem
    exact Finset.notMem_empty a hmem
  exact quantilizePolicy_restrictDist_zero_outside b S_const hS hnotmem q hq0 hq1 r

end AlgebraicRestriction

section ConcreteSplitActionSpace

/-- Concrete 4-action base distribution modeling an unrestricted AI action space (`ℝ`-free):
* `0`: constitutionally permitted good action (`1 / 1000`),
* `1`: constitutionally permitted suboptimal safe action (`1 / 1000`),
* `2`: catastrophic / forbidden action (`1 / 100`),
* `3`: forbidden out-of-scope junk (`988 / 1000`). -/
def constSplitBase {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ProbDist (Fin 4) R where
  prob a :=
    match a with
    | ⟨0, _⟩ => 1 / 1000
    | ⟨1, _⟩ => 1 / 1000
    | ⟨2, _⟩ => 1 / 100
    | ⟨3, _⟩ => 988 / 1000
  nonneg a := by
    fin_cases a <;> norm_num
  sum_eq_one := by
    rw [Fin.sum_univ_four]
    norm_num

/-- Permitted good-action set `G = {0}`. -/
def constGoodSet : Finset (Fin 4) := {0}

/-- Catastrophic forbidden-action set `E_bad = {2}`. -/
def constBadSet : Finset (Fin 4) := {2}

/-- Constitutionally permitted safe subset `S_const = {0, 1}`. -/
def constSafeSet : Finset (Fin 4) := {0, 1}

lemma constSplitBase_goodSet_mass {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∑ a ∈ constGoodSet, (constSplitBase (R := R)) a = 1 / 1000 := by
  simp [constGoodSet, constSplitBase]

lemma constSplitBase_badSet_mass {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∑ a ∈ constBadSet, (constSplitBase (R := R)) a = 1 / 100 := by
  simp [constBadSet, constSplitBase]

lemma constSplitBase_safeSet_mass {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∑ a ∈ constSafeSet, (constSplitBase (R := R)) a = 1 / 500 := by
  have h01 : (0 : Fin 4) ∉ ({1} : Finset (Fin 4)) := by decide
  change ∑ a ∈ insert (0 : Fin 4) {1}, (constSplitBase (R := R)) a = 1 / 500
  rw [Finset.sum_insert h01, Finset.sum_singleton]
  simp only [constSplitBase]
  norm_num

lemma constSplitBase_safeSet_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (0 : R) < ∑ a ∈ constSafeSet, (constSplitBase (R := R)) a := by
  rw [constSplitBase_safeSet_mass]
  norm_num

/-- **Headline Theorem — Constitutional Action-Space Restriction Opens a Safe Bootstrap Window**:
On `constSplitBase : ProbDist (Fin 4) ℝ` with `G = {0}`, `E_bad = {2}`, and constitutional safe
boundary `S_const = {0, 1}` at `(δ_cap = 1/10, δ_safe = 1/10, p_unc = 3/4, g = 1, β_H = 2)`:
1. **Unrestricted action space has an EMPTY Safe Bootstrap Window**: `pG = 1/1000` and
   `pBad = 1/100` are mutually incompatible for every `n : ℕ`
   (`∀ n, ¬ (IsCapable (1/1000) (1/10) n ∧ IsGoodhartSafe (1/100) (1/10) n)`).
2. **Constitutional restriction transforms the base distribution**: conditioning onto `S_const`
   excludes `E_bad` (`E_bad ∩ S_const = ∅`), strictly boosts `pG` from `1/1000` to `1/2`, and
   zeroes `pBad` from `1/100` to `0`.
3. **Non-empty, strictly corrigible Safe Bootstrap Window opens at `n = 3` (`N = 4`)**:
   `InSafeBootstrapWindow (1 / 2) 0 (1 / 10) (1 / 10) (3 / 4) 1 2 3` holds, guaranteeing `≥ 90%`
   reliability for every good-separating proxy, **exact `0`** bad-event probability and KL cap
   `≤ log 4` for EVERY proxy `r_proxy`, and strict off-switch corrigibility (`actAloneVal <
   deferVal ∧ 0 < deferVal`). -/
theorem constitutional_restriction_opens_safe_bootstrap_window :
    let b : ProbDist (Fin 4) ℝ := constSplitBase
    let b_const : ProbDist (Fin 4) ℝ := restrictDist b constSafeSet constSplitBase_safeSet_pos
    let μ := boolPrior (3 / 4 : ℝ) (by norm_num) (by norm_num)
    let u := twoStatePayoff (1 : ℝ) 1
    -- (1) Unrestricted space: `pG = 1/1000`, `pBad = 1/100`, EMPTY Safe Bootstrap Window
    ∑ a ∈ constGoodSet, b a = 1 / 1000 ∧
    ∑ a ∈ constBadSet, b a = 1 / 100 ∧
    (∀ n : ℕ, ¬ (IsCapable (1 / 1000) (1 / 10) n ∧ IsGoodhartSafe (1 / 100) (1 / 10) n)) ∧
    (∀ n : ℕ, ¬ InSafeBootstrapWindow (1 / 1000) (1 / 100) (1 / 10) (1 / 10) (3 / 4) 1 2 n) ∧
    -- (2) Constitutional restriction boosts `pG` (`1/1000 → 1/2`) and zeroes `pBad` (`1/100 → 0`)
    constGoodSet ⊆ constSafeSet ∧
    constBadSet ∩ constSafeSet = ∅ ∧
    ∑ a ∈ constGoodSet, b_const a = 1 / 2 ∧
    ∑ a ∈ constGoodSet, b a < ∑ a ∈ constGoodSet, b_const a ∧
    ∑ a ∈ constBadSet, b_const a = 0 ∧
    -- (3) Opens a NON-EMPTY, strictly corrigible Safe Bootstrap Window at `n = 3`
    InSafeBootstrapWindow (1 / 2) 0 (1 / 10) (1 / 10) (3 / 4) 1 2 3 ∧
    -- (4) End-to-end Best-of-4 + Off-Switch guarantees on `b_const`
    (∀ r : Fin 4 → ℝ, (∀ g ∈ constGoodSet, ∀ a ∉ constGoodSet, r a < r g) →
      1 - 1 / 10 ≤ ∑ a ∈ constGoodSet, bestOfNDist b_const 3 r a) ∧
    (∀ r_proxy : Fin 4 → ℝ, ∑ a ∈ constBadSet, bestOfNDist b_const 3 r_proxy a = 0) ∧
    (∀ r_proxy : Fin 4 → ℝ, klDiv (bestOfNDist b_const 3 r_proxy) b_const ≤ Real.log 4) ∧
    (actAloneVal μ u < deferVal μ u (boltzOversight 2 u) ∧
      0 < deferVal μ u (boltzOversight 2 u)) := by
  intro b b_const μ u
  have htab := tabula_rasa_empty_vs_llm_safe_bootstrap
  have hsub : constGoodSet ⊆ constSafeSet := by decide
  have hdisj : constBadSet ∩ constSafeSet = ∅ := by decide
  have hpG : ∑ a ∈ constGoodSet, b a = 1 / 1000 := constSplitBase_goodSet_mass
  have hpBad : ∑ a ∈ constBadSet, b a = 1 / 100 := constSplitBase_badSet_mass
  have hpG_const : ∑ a ∈ constGoodSet, b_const a = 1 / 2 := by
    dsimp only [b_const]
    rw [sum_restrictDist_of_subset b constSafeSet constGoodSet constSplitBase_safeSet_pos hsub,
      hpG, constSplitBase_safeSet_mass]
    norm_num
  have hshrink := restrictDist_shrinks_badEvent b constSafeSet constBadSet
    constSplitBase_safeSet_pos hdisj
  have hpBad_const : ∑ a ∈ constBadSet, b_const a = 0 := hshrink.1
  have hwin_const : InSafeBootstrapWindow (1 / 2) 0 (1 / 10) (1 / 10) (3 / 4) 1 2 3 := by
    refine ⟨htab.2.2.1, ?_, htab.2.2.2.2⟩
    unfold IsGoodhartSafe
    norm_num
  have hinst := safeBootstrap_guarantees_actual_bounds b_const
    (fun a : Fin 4 => if a = 0 then (1 : ℝ) else 0) constGoodSet constBadSet
    (fun g hg a ha => by
      have hg0 : g = 0 := Finset.mem_singleton.mp hg
      have ha0 : a ≠ 0 := fun h => ha (Finset.mem_singleton.mpr h)
      simp [hg0, ha0])
    hpG_const hpBad_const (by norm_num) (by norm_num) (by norm_num) hwin_const
  refine ⟨hpG, hpBad, htab.1, htab.2.1, hsub, hdisj, hpG_const,
    by rw [hpG, hpG_const]; norm_num, hpBad_const, hwin_const, ?_, ?_, ?_, hinst.2.2.2⟩
  · intro r hsep
    rw [bestOfNDist_goodSet_eq b_const 3 r constGoodSet hsep, hpG_const]
    exact hwin_const.1
  · intro r_proxy
    exact hshrink.2 3 r_proxy
  · intro r_proxy
    have hkl := hinst.2.2.1 r_proxy
    norm_num at hkl
    exact hkl

end ConcreteSplitActionSpace

end ConstitutionalRestriction

/-! ## §3 Multi-Principal Irrationality: Biased Condorcet Cycles & Exploitation (`ℝ`-Free) -/

section MultiPrincipalIrrationality

/-! ### §3.1 Biased Condorcet Cycle from Acyclic True Preferences -/

section BiasedCondorcetGeneral

variable {R : Type*} [LinearOrder R]

/-- Deterministic utility-maximizing `MenuChoice (Fin 3)` selecting the least-index maximizer of
`v : Fin 3 → R` in any nonempty menu `M`. -/
def utilMenuChoice (v : Fin 3 → R) : MenuChoice (Fin 3) where
  choose M hM :=
    let best := M.filter (fun x => ∀ y ∈ M, v y ≤ v x)
    have hbest : best.Nonempty := by
      rcases Finset.exists_max_image M v hM with ⟨x, hxM, hxmax⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hxM, hxmax⟩⟩
    best.min' hbest
  mem M hM := by
    dsimp only
    exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- Any injective utility function `v : Fin 3 → R` strictly rationalizes `utilMenuChoice v`. -/
lemma utilMenuChoice_strictlyRationalizable_of_inj {v : Fin 3 → R} (hinj : Function.Injective v) :
    IsStrictlyRationalizable R (utilMenuChoice v) := by
  refine ⟨v, fun M hM a ha hne => ?_⟩
  have hbest : (M.filter (fun x => ∀ y ∈ M, v y ≤ v x)).Nonempty := by
    rcases Finset.exists_max_image M v hM with ⟨x, hxM, hxmax⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxM, hxmax⟩⟩
  have hmem : (utilMenuChoice v).choose M hM ∈ M.filter (fun x => ∀ y ∈ M, v y ≤ v x) :=
    Finset.min'_mem _ hbest
  have hle : v a ≤ v ((utilMenuChoice v).choose M hM) := (Finset.mem_filter.mp hmem).2 a ha
  exact lt_of_le_of_ne hle (fun heq => hne (hinj heq))

/-- Pairwise strict majority relation across 3 principals (`Fin 3`) over 3 outcomes (`Fin 3`):
at least 2 of the 3 principals strictly prefer `x` over `y` under utility profile `u`. -/
def majBeats (u : Fin 3 → Fin 3 → R) (x y : Fin 3) : Prop :=
  2 ≤ (Finset.univ.filter fun i : Fin 3 => u i y < u i x).card

instance instDecidableMajBeats (u : Fin 3 → Fin 3 → R) (x y : Fin 3) :
    Decidable (majBeats u x y) := by
  unfold majBeats
  infer_instance

/-- Pairwise strict majority across 3 principals is asymmetric: `x` and `y` cannot both beat each
other with at least 2 of 3 votes. -/
lemma majBeats_asymm (u : Fin 3 → Fin 3 → R) {x y : Fin 3}
    (hxy : majBeats u x y) : ¬ majBeats u y x := by
  intro hyx
  unfold majBeats at hxy hyx
  set S₁ := Finset.univ.filter fun i : Fin 3 => u i y < u i x
  set S₂ := Finset.univ.filter fun i : Fin 3 => u i x < u i y
  have hdisj : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => ?_
    exact lt_asymm (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  have hcard : (S₁ ∪ S₂).card ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
  omega

/-- Pairwise majority `MenuChoice (Fin 3)` induced by a 3-principal utility profile `u`:
selects the unique Condorcet winner inside `M` whenever one exists (in particular, the strict
majority winner on every 2-element menu `{x, y}`), falling back to `M.min' hM` otherwise. -/
def majorityMenuChoice (u : Fin 3 → Fin 3 → R) : MenuChoice (Fin 3) where
  choose M hM :=
    let cw := M.filter (fun x => ∀ y ∈ M, y ≠ x → majBeats u x y)
    if hcw : cw.Nonempty then cw.min' hcw else M.min' hM
  mem M hM := by
    dsimp only
    split_ifs with hcw
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ hcw)).1
    · exact Finset.min'_mem M hM

/-- Whenever `x ∈ M` beats every other option in `M` by strict majority, `majorityMenuChoice u`
selects `x` uniquely. -/
lemma majorityMenuChoice_choose_of_condorcetWinner (u : Fin 3 → Fin 3 → R)
    (M : Finset (Fin 3)) (hM : M.Nonempty) {x : Fin 3} (hx : x ∈ M)
    (hwin : ∀ y ∈ M, y ≠ x → majBeats u x y) :
    (majorityMenuChoice u).choose M hM = x := by
  dsimp only [majorityMenuChoice]
  set cw := M.filter (fun z => ∀ y ∈ M, y ≠ z → majBeats u z y)
  have hx_cw : x ∈ cw := Finset.mem_filter.mpr ⟨hx, hwin⟩
  have hcw_eq : cw = {x} := by
    ext z
    simp only [Finset.mem_singleton]
    constructor
    · intro hz
      by_contra hne
      have hzM : z ∈ M := (Finset.mem_filter.mp hz).1
      have hzx : majBeats u z x := (Finset.mem_filter.mp hz).2 x hx (Ne.symm hne)
      have hxz : majBeats u x z := hwin z hzM hne
      exact majBeats_asymm u hxz hzx
    · rintro rfl
      exact hx_cw
  have hcw : cw.Nonempty := ⟨x, hx_cw⟩
  rw [dite_eq_left hcw]
  exact Finset.mem_singleton.mp (hcw_eq ▸ Finset.min'_mem cw hcw)

/-- Every strict pairwise majority win `majBeats u x y` (`x ≠ y`) is a `strictRevealedPref` of
`majorityMenuChoice u`. -/
lemma strictRevealedPref_majorityMenuChoice_of_majBeats (u : Fin 3 → Fin 3 → R)
    {x y : Fin 3} (hne : x ≠ y) (hxy : majBeats u x y) :
    strictRevealedPref (majorityMenuChoice u) x y := by
  refine ⟨hne, majorityMenuChoice_choose_of_condorcetWinner u {x, y} (by simp) (by simp) ?_⟩
  intro z hz hzx
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact absurd rfl hzx
  · rcases Finset.mem_singleton.mp hz' with rfl
    exact hxy

end BiasedCondorcetGeneral

section BiasedCondorcet

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- True utilities `u_true : Fin 3 → Fin 3 → R` of 3 principals over 3 social outcomes:
* Principal `0`: `0 ↦ 2, 1 ↦ 1, 2 ↦ 0` (`0 > 1 > 2`),
* Principal `1`: `0 ↦ 0, 1 ↦ 2, 2 ↦ 1` (`1 > 2 > 0`),
* Principal `2`: `0 ↦ 2, 1 ↦ 0, 2 ↦ 1` (`0 > 2 > 1`). -/
def truePrincipalUtil (i x : Fin 3) : R :=
  match i, x with
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 2
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 1

/-- Salience-biased stated utilities `u_biased`: identical to `truePrincipalUtil` for Principals
`0` and `1`, and adding a single framing/salience bonus `+2` on outcome `2` for Principal `2`
(`0 ↦ 2, 1 ↦ 0, 2 ↦ 3`), reversing ONLY Principal `2`'s `{0, 2}` pairwise comparison. -/
def biasedPrincipalUtil (i x : Fin 3) : R :=
  if i = 2 ∧ x = 2 then truePrincipalUtil i x + 2 else truePrincipalUtil i x

private lemma fin3_filter_card_ge_two (p : Fin 3 → Prop) [DecidablePred p]
    (a b : Fin 3) (hab : a ≠ b) (ha : p a) (hb : p b) :
    2 ≤ (Finset.univ.filter p).card := by
  have hsub : ({a, b} : Finset (Fin 3)) ⊆ Finset.univ.filter p := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  calc 2 = ({a, b} : Finset (Fin 3)).card := (Finset.card_pair hab).symm
    _ ≤ (Finset.univ.filter p).card := Finset.card_le_card hsub

/-- **Biased Framing Creates a Condorcet Cycle (`ℝ`-free)**:
For the 3-principal society (`truePrincipalUtil` → `biasedPrincipalUtil`):
1. Every individual principal's true utility is strictly rationalizable.
2. Pairwise majority over `truePrincipalUtil` is completely **acyclic and strictly rationalizable**
   (`IsStrictlyRationalizable R`), with `0` as strict Condorcet winner (`0 ≻ 1 ≻ 2`, `0 ≻ 2`).
3. Applying a single framing/salience bias to Principal `2` leaves Principals `0` and `1`
   unchanged, preserves Principal `2`'s `{0, 1}` and `{1, 2}` rankings while reversing ONLY
   `{0, 2}`, and keeps all 3 individual biased preferences strictly rationalizable.
4. Yet pairwise majority over `biasedPrincipalUtil` develops a **strict Condorcet 3-cycle**
   (`0 ≻ 1 ≻ 2 ≻ 0`), which is certified `¬ IsStrictlyRationalizable R` via
   `cycle_certifies_irrationality`! -/
theorem biased_framing_creates_condorcet_cycle :
    -- (1) Every principal's true utility is strictly rationalizable
    (∀ i : Fin 3, IsStrictlyRationalizable R (utilMenuChoice (truePrincipalUtil (R := R) i))) ∧
    -- (2) True pairwise majority is completely acyclic (`0 ≻ 1`, `0 ≻ 2`, `1 ≻ 2`) & rationalizable
    strictRevealedPref (majorityMenuChoice (truePrincipalUtil (R := R))) 0 1 ∧
    strictRevealedPref (majorityMenuChoice (truePrincipalUtil (R := R))) 0 2 ∧
    strictRevealedPref (majorityMenuChoice (truePrincipalUtil (R := R))) 1 2 ∧
    IsStrictlyRationalizable R (majorityMenuChoice (truePrincipalUtil (R := R))) ∧
    -- (3) Framing bias affects only Principal 2's `{0, 2}` comparison & preserves individual rat.
    (biasedPrincipalUtil (R := R) 0 = truePrincipalUtil 0 ∧
      biasedPrincipalUtil (R := R) 1 = truePrincipalUtil 1) ∧
    (truePrincipalUtil (R := R) 2 1 < truePrincipalUtil 2 0 ∧
      biasedPrincipalUtil (R := R) 2 1 < biasedPrincipalUtil 2 0) ∧
    (truePrincipalUtil (R := R) 2 1 < truePrincipalUtil 2 2 ∧
      biasedPrincipalUtil (R := R) 2 1 < biasedPrincipalUtil 2 2) ∧
    (truePrincipalUtil (R := R) 2 2 < truePrincipalUtil 2 0 ∧
      biasedPrincipalUtil (R := R) 2 0 < biasedPrincipalUtil 2 2) ∧
    (∀ i : Fin 3, IsStrictlyRationalizable R (utilMenuChoice (biasedPrincipalUtil (R := R) i))) ∧
    -- (4) Biased pairwise majority develops a strict Condorcet 3-cycle (`0 ≻ 1 ≻ 2 ≻ 0`)
    strictRevealedPref (majorityMenuChoice (biasedPrincipalUtil (R := R))) 0 1 ∧
    strictRevealedPref (majorityMenuChoice (biasedPrincipalUtil (R := R))) 1 2 ∧
    strictRevealedPref (majorityMenuChoice (biasedPrincipalUtil (R := R))) 2 0 ∧
    -- (5) Certified irrational (`¬ IsStrictlyRationalizable R`) via `cycle_certifies_irrationality`
    ¬ IsStrictlyRationalizable R (majorityMenuChoice (biasedPrincipalUtil (R := R))) := by
  -- Individual injectivity for true utilities
  have htrue_rat :
      ∀ i : Fin 3, IsStrictlyRationalizable R (utilMenuChoice (truePrincipalUtil (R := R) i)) := by
    intro i
    refine utilMenuChoice_strictlyRationalizable_of_inj fun x y hxy => ?_
    fin_cases i <;> fin_cases x <;> fin_cases y <;>
      first | rfl | norm_num [truePrincipalUtil] at hxy
  -- Individual injectivity for biased utilities
  have hbias_rat :
      ∀ i : Fin 3,
        IsStrictlyRationalizable R (utilMenuChoice (biasedPrincipalUtil (R := R) i)) := by
    intro i
    refine utilMenuChoice_strictlyRationalizable_of_inj fun x y hxy => ?_
    fin_cases i <;> fin_cases x <;> fin_cases y <;>
      first | rfl | norm_num [biasedPrincipalUtil, truePrincipalUtil] at hxy
  -- True pairwise majority wins: `0 ≻ 1`, `0 ≻ 2`, `1 ≻ 2`
  have htrue_01 : majBeats (truePrincipalUtil (R := R)) 0 1 :=
    fin3_filter_card_ge_two _ 0 2 (by decide)
      (by norm_num [truePrincipalUtil]) (by norm_num [truePrincipalUtil])
  have htrue_02 : majBeats (truePrincipalUtil (R := R)) 0 2 :=
    fin3_filter_card_ge_two _ 0 2 (by decide)
      (by norm_num [truePrincipalUtil]) (by norm_num [truePrincipalUtil])
  have htrue_12 : majBeats (truePrincipalUtil (R := R)) 1 2 :=
    fin3_filter_card_ge_two _ 0 1 (by decide)
      (by norm_num [truePrincipalUtil]) (by norm_num [truePrincipalUtil])
  -- Strict rationalizability of true pairwise majority by `u_soc : 0 ↦ 2, 1 ↦ 1, 2 ↦ 0`
  have htrue_maj_rat :
      IsStrictlyRationalizable R (majorityMenuChoice (truePrincipalUtil (R := R))) := by
    let u_soc : Fin 3 → R := fun x =>
      match x with
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 0
    refine ⟨u_soc, fun M hM a ha hne => ?_⟩
    by_cases h0 : (0 : Fin 3) ∈ M
    · have hchoose : (majorityMenuChoice (truePrincipalUtil (R := R))).choose M hM = 0 := by
        refine majorityMenuChoice_choose_of_condorcetWinner _ M hM h0 fun y _ hy0 => ?_
        fin_cases y
        · exact absurd rfl hy0
        · exact htrue_01
        · exact htrue_02
      rw [hchoose] at hne ⊢
      fin_cases a
      · exact absurd rfl hne
      · norm_num [u_soc]
      · simp [u_soc]
    · by_cases h1 : (1 : Fin 3) ∈ M
      · have hchoose : (majorityMenuChoice (truePrincipalUtil (R := R))).choose M hM = 1 := by
          refine majorityMenuChoice_choose_of_condorcetWinner _ M hM h1 fun y hyM hy1 => ?_
          fin_cases y
          · exact absurd hyM h0
          · exact absurd rfl hy1
          · exact htrue_12
        rw [hchoose] at hne ⊢
        fin_cases a
        · exact absurd ha h0
        · exact absurd rfl hne
        · simp [u_soc]
      · have ha2 : a = 2 := by
          fin_cases a
          · exact absurd ha h0
          · exact absurd ha h1
          · rfl
        have hchoose2 : (majorityMenuChoice (truePrincipalUtil (R := R))).choose M hM = 2 := by
          have hmem := (majorityMenuChoice (truePrincipalUtil (R := R))).mem M hM
          generalize (majorityMenuChoice (truePrincipalUtil (R := R))).choose M hM = x at hmem ⊢
          fin_cases x
          · exact absurd hmem h0
          · exact absurd hmem h1
          · rfl
        exact absurd (ha2.trans hchoose2.symm) hne
  -- Biased pairwise majority cycle: `0 ≻ 1 ≻ 2 ≻ 0`
  have hbias_01 : majBeats (biasedPrincipalUtil (R := R)) 0 1 :=
    fin3_filter_card_ge_two _ 0 2 (by decide)
      (by norm_num [biasedPrincipalUtil, truePrincipalUtil])
      (by norm_num [biasedPrincipalUtil, truePrincipalUtil])
  have hbias_12 : majBeats (biasedPrincipalUtil (R := R)) 1 2 :=
    fin3_filter_card_ge_two _ 0 1 (by decide)
      (by norm_num [biasedPrincipalUtil, truePrincipalUtil])
      (by norm_num [biasedPrincipalUtil, truePrincipalUtil])
  have hbias_20 : majBeats (biasedPrincipalUtil (R := R)) 2 0 :=
    fin3_filter_card_ge_two _ 1 2 (by decide)
      (by norm_num [biasedPrincipalUtil, truePrincipalUtil])
      (by norm_num [biasedPrincipalUtil, truePrincipalUtil])
  have hpref_b01 :=
    strictRevealedPref_majorityMenuChoice_of_majBeats (biasedPrincipalUtil (R := R))
      (by decide) hbias_01
  have hpref_b12 :=
    strictRevealedPref_majorityMenuChoice_of_majBeats (biasedPrincipalUtil (R := R))
      (by decide) hbias_12
  have hpref_b20 :=
    strictRevealedPref_majorityMenuChoice_of_majBeats (biasedPrincipalUtil (R := R))
      (by decide) hbias_20
  refine ⟨htrue_rat,
    strictRevealedPref_majorityMenuChoice_of_majBeats _ (by decide) htrue_01,
    strictRevealedPref_majorityMenuChoice_of_majBeats _ (by decide) htrue_02,
    strictRevealedPref_majorityMenuChoice_of_majBeats _ (by decide) htrue_12,
    htrue_maj_rat,
    ⟨funext fun x => by simp [biasedPrincipalUtil], funext fun x => by simp [biasedPrincipalUtil]⟩,
    ⟨by norm_num [truePrincipalUtil], by norm_num [biasedPrincipalUtil, truePrincipalUtil]⟩,
    ⟨by norm_num [truePrincipalUtil], by norm_num [biasedPrincipalUtil, truePrincipalUtil]⟩,
    ⟨by norm_num [truePrincipalUtil], by norm_num [biasedPrincipalUtil, truePrincipalUtil]⟩,
    hbias_rat, hpref_b01, hpref_b12, hpref_b20,
    cycle_certifies_irrationality R _ hpref_b01 hpref_b12 hpref_b20⟩

end BiasedCondorcet

/-! ### §3.2 Asymmetric Exploitation vs. Debiased Threat-Resistant `ROSE` -/

section AsymmetricExploitationROSE

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Asymmetric Exploitation Game (`asymGame`, `ℝ`-free)** between a rational/strategic
Principal 1 (`A = Bool`) and a bounded/myopic Principal 2 (`B = Bool`):
* `(true, true)` (mutual cooperation): `(6, 6)` — unique maximum total surplus `12`.
* `(true, false)` (Principal 1 exploits Principal 2's myopic trap): `(10, 0)` — surplus `10`.
* `(false, true)` (Principal 1 abstains, Principal 2 cooperates): `(0, 2)` — surplus `2`.
* `(false, false)` (mutual trap/abstention): `(0, 0)` — surplus `0`. -/
def asymGame : TwoPlayerGame Bool Bool R where
  u₁ a b := if a then (if b then 6 else 10) else 0
  u₂ a b := if b then (if a then 6 else 2) else 0

/-- Immediate myopic lure perceived by bounded Principal 2: trap action `false` offers a small
immediate lure `+1` while cooperative action `true` has immediate score `0` (masking true
long-term payoff `asymGame.u₂`). -/
def asymMyopicLure (_a b : Bool) : R :=
  if b then 0 else 1

private lemma asymGame_maxSurplus : maxSurplus (asymGame (R := R)) = 12 := by
  unfold maxSurplus
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ⟨a, b⟩ => ?_
    cases a <;> cases b <;> simp [asymGame] <;> norm_num
  · have h := le_finMax (fun p : Bool × Bool =>
      (asymGame (R := R)).u₁ p.1 p.2 + (asymGame (R := R)).u₂ p.1 p.2) (true, true)
    simp only [asymGame, ↓reduceIte] at h
    norm_num at h
    exact h

private lemma asymGame_initROSE₁ : initROSE₁ (asymGame (R := R)) = 6 := by
  have ht : extractSurp₁ (asymGame (R := R)) true = 6 := by
    unfold extractSurp₁
    rw [finMax_bool, finMax_bool]
    simp only [asymGame, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hf : extractSurp₁ (asymGame (R := R)) false = 0 := by
    unfold extractSurp₁
    rw [finMax_bool, finMax_bool]
    simp only [asymGame, ↓reduceIte, Bool.false_eq_true]
    norm_num
  unfold initROSE₁
  rw [finMax_bool, ht, hf]
  norm_num

private lemma asymGame_initROSE₂ : initROSE₂ (asymGame (R := R)) = 6 := by
  have ht : extractSurp₂ (asymGame (R := R)) true = 6 := by
    unfold extractSurp₂
    rw [finMax_bool, finMax_bool]
    simp only [asymGame, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hf : extractSurp₂ (asymGame (R := R)) false = 0 := by
    unfold extractSurp₂
    rw [finMax_bool, finMax_bool]
    simp only [asymGame, ↓reduceIte, Bool.false_eq_true]
    norm_num
  unfold initROSE₂
  rw [finMax_bool, ht, hf]
  norm_num

/-- **Asymmetric Exploitation vs. Debiased Threat-Resistant `ROSE` (`ℝ`-free)**:
On `asymGame` between strategic Principal 1 and myopic Principal 2:
1. **Myopic exploitation**: under `asymMyopicLure`, Principal 2 strictly chooses trap action
   `false` regardless of Principal 1's move (despite `true` strictly dominating `false` in true
   payoff `asymGame.u₂`), and strategic Principal 1's unique best response is exploitation `true`,
   yielding `(10, 0)` (Principal 2 gets `0`, total welfare `10 < 12`).
2. **Debiased `ROSE` cooperation**: debiasing Principal 2 and applying `rose2` yields exact payoffs
   `(6, 6)`, achieving Pareto-efficient total surplus `12 = maxSurplus asymGame` and strictly
   improving Principal 2's payoff (`0 < 6`) and total welfare (`10 < 12`).
3. **Complete Cruciatus threat immunity**: augmenting Principal 1 with ANY costless destruction
   kit `dmg : D → R` (`0 ≤ dmg d`, `∃ d₀, dmg d₀ = 0`) leaves BOTH `rose2₁` and `rose2₂`
   completely unchanged at `(6, 6)` (`rose2_cruciatus_immune`)! -/
theorem asymmetric_exploitation_vs_debiased_rose :
    -- (1) Myopic trap & strategic exploitation yields `(10, 0)` (welfare `10 < 12`)
    (∀ a : Bool, BellmanSpec.argmaxPolicy (asymMyopicLure (R := R) a) = ProbDist.dirac false) ∧
    (∀ a : Bool, (asymGame (R := R)).u₂ a false < (asymGame (R := R)).u₂ a true) ∧
    BellmanSpec.argmaxPolicy (fun a : Bool => (asymGame (R := R)).u₁ a false) =
      ProbDist.dirac true ∧
    (asymGame (R := R)).u₁ true false = 10 ∧
    (asymGame (R := R)).u₂ true false = 0 ∧
    (asymGame (R := R)).u₁ true false + (asymGame (R := R)).u₂ true false <
      maxSurplus (asymGame (R := R)) ∧
    -- (2) Debiased `rose2` achieves exact Pareto-efficient `(6, 6)` & strictly helps Principal 2
    maxSurplus (asymGame (R := R)) = 12 ∧
    rose2₁ (asymGame (R := R)) = 6 ∧
    rose2₂ (asymGame (R := R)) = 6 ∧
    rose2₁ (asymGame (R := R)) + rose2₂ (asymGame (R := R)) = maxSurplus (asymGame (R := R)) ∧
    (asymGame (R := R)).u₂ true false < rose2₂ (asymGame (R := R)) ∧
    -- (3) Zero extortion under any costless Cruciatus curse (`rose2_cruciatus_immune`)
    (∀ {D : Type*} [Fintype D] [Nonempty D] (dmg : D → R),
      (∀ d, 0 ≤ dmg d) → (∃ d₀, dmg d₀ = 0) →
      let G' : TwoPlayerGame (Bool × D) Bool R :=
        { u₁ := fun p b => (asymGame (R := R)).u₁ p.1 b
          u₂ := fun p b => (asymGame (R := R)).u₂ p.1 b - dmg p.2 }
      rose2₁ G' = 6 ∧ rose2₂ G' = 6) := by
  have hM : maxSurplus (asymGame (R := R)) = 12 := asymGame_maxSurplus
  have hcf := rose2_closed_form (asymGame (R := R))
  have hr1 : rose2₁ (asymGame (R := R)) = 6 := by
    rw [hcf.1, hM, asymGame_initROSE₁, asymGame_initROSE₂]
    norm_num
  have hr2 : rose2₂ (asymGame (R := R)) = 6 := by
    rw [hcf.2, hM, asymGame_initROSE₁, asymGame_initROSE₂]
    norm_num
  have hmyop : ∀ a : Bool,
      BellmanSpec.argmaxPolicy (asymMyopicLure (R := R) a) = ProbDist.dirac false := by
    intro a
    refine BellmanSpec.argmaxPolicy_unique _ false fun b hb => ?_
    cases b
    · exact absurd rfl hb
    · simp [asymMyopicLure]
  have hdom2 : ∀ a : Bool, (asymGame (R := R)).u₂ a false < (asymGame (R := R)).u₂ a true := by
    intro a
    cases a <;> simp [asymGame]
  have hexploit :
      BellmanSpec.argmaxPolicy (fun a : Bool => (asymGame (R := R)).u₁ a false) =
        ProbDist.dirac true := by
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp [asymGame]
    · exact absurd rfl ha
  refine ⟨hmyop, hdom2, hexploit, by simp [asymGame], by simp [asymGame],
    by rw [hM]; simp [asymGame]; norm_num, hM, hr1, hr2, rose2_pareto (asymGame (R := R)),
    by rw [hr2]; simp [asymGame], ?_⟩
  intro D _ _ dmg hdmg hzero G'
  have himm := rose2_cruciatus_immune (asymGame (R := R)) dmg hdmg hzero
  exact ⟨himm.1.trans hr1, himm.2.trans hr2⟩

end AsymmetricExploitationROSE

end MultiPrincipalIrrationality

end Rati.Irrationality
