/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Evidence
import Rati.LogicalInduction.GradedProposer
import Rati.LogicalInduction.SharedFeatures
import Rati.LogicalInduction.UnconditionalSuite

/-!
# Publishing a learned price stream

One market covers the fifteen section 4 implications and a countable family
of moving inequalities. There are two constructors. The existence result
allows arbitrary bounded rational semantics. The algorithm uses explicit
finite projections and accepts any learned proposal. Its checks use the
published history, including all past corrections.
-/

namespace Rati.LogicalInduction.CertifiedTraining

open Existence MovingClaims UnconditionalSuite SharedFeatures Proposer

variable {Φ World Report : Type*} (D : Evidence World Φ Report)
variable (pool : CountableSection4Pool Φ) (audit : ℕ → ℕ → Test Φ)

/-- The predicates in the section 4 suite retain their individual premises.
An audit need only be certified when invoking its particular bound. -/
structure Guarantees [Countable Φ] (P : Market Φ ℚ) : Prop where
  protectedLI : IsLogicalInductorStream D.stream D.eval
    ((withTests (poolEfficiencyClass pool) audit).toTraderClass P) P
  suite : SatisfiesPoolLIA D.stream D.eval pool P
  loss : ∀ k, (∀ n, Nonempty (D.Certificate n (audit k n))) →
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1), (audit k n).loss (P n) ≤ C

theorem guarantees [Countable Φ] {w : World} (hw : D.Survives w) {P : Market Φ ℚ}
    (hP : ∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1)
    (li : IsLogicalInductorStream D.stream D.eval
      ((withTests (poolEfficiencyClass pool) audit).toTraderClass P) P) :
    Guarantees D pool audit P := by
  have live : D.stream.limit.Nonempty := ⟨w, (D.mem_limit w).mpr hw⟩
  refine ⟨li, satisfiesPoolLIA_of_isLI live (fun v _ => D.unit v) pool hP ?_, ?_⟩
  · rintro T ⟨S, hs, rfl⟩
    exact li _ ⟨S, Or.inl hs, rfl⟩
  · intro k cert
    refine Test.bounded_loss (fun n => live.mono (D.stream.limit_subset n)) li (audit k)
      (fun n => ?_) (Or.inr ⟨k, rfl⟩)
    obtain ⟨c⟩ := cert n
    exact c.valid

/-- This market needs no finite-image assumption, including on joint payoffs. -/
theorem graded_exists [Countable Φ] {w : World} (hw : D.Survives w) :
    ∃ P, Guarantees D pool audit P := by
  obtain ⟨P, hp, li⟩ := GradedClaims.lia_exists_bounded (W := D.stream) (eval := D.eval)
    (fun v _ => D.unit v) (withTests (poolEfficiencyClass pool) audit)
  exact ⟨P, guarantees D pool audit hw hp li⟩

variable [Encodable Φ]

private abbrev Code := ℕ × ℕ × ℚ × ℚ × ℚ × ℚ

private def readCode : Code → ExprStrategy Φ ℚ
  | (0, i, _, _, _, _) => Test.strategy (audit i)
  | (1, i, a, b, _, _) => Section4WitnessIdx.toStrategy pool (.preempt i a b)
  | (2, i, e, _, _, _) => Section4WitnessIdx.toStrategy pool (.persistUp i e)
  | (3, i, e, _, _, _) => Section4WitnessIdx.toStrategy pool (.selfTrustUp i e)
  | (4, i, e, _, _, _) => Section4WitnessIdx.toStrategy pool (.selfTrustLo i e)
  | (5, i, a, b, r, d) => Section4WitnessIdx.toStrategy pool (.kellyCalibLo i a b r d)
  | (6, i, a, b, r, d) => Section4WitnessIdx.toStrategy pool (.kellyCalibHi i a b r d)
  | (7, i, a, b, _, _) => Section4WitnessIdx.toStrategy pool (.kellyPseudo i a b)
  | (_, i, _, _, _, _) => coreEnum i

/-- A single enumeration of the logical, feedback and additional audit traders. -/
def enumerate (k : ℕ) : ExprStrategy Φ ℚ :=
  readCode pool audit ((Encodable.decode (α := Code) k).getD (8, 0, 0, 0, 0, 0))

theorem covers : ∀ S ∈ (withTests (poolEfficiencyClass pool) audit).strategies,
    ∃ k, enumerate pool audit k = S := by
  have code (c : Code) : ∃ k, enumerate pool audit k = readCode pool audit c := by
    obtain ⟨k, hk⟩ := Encodable.surjective_decode_getD Code (8, 0, 0, 0, 0, 0) c
    exact ⟨k, congrArg (readCode pool audit) hk⟩
  rintro S (⟨w, rfl⟩ | ⟨i, rfl⟩)
  · cases w with
    | core c =>
      obtain ⟨k, hk⟩ := coreEnum_covers c.toStrategy ⟨c, rfl⟩
      exact (code (8, k, 0, 0, 0, 0)).imp fun _ h => h.trans hk
    | preempt i a b => exact code (1, i, a, b, 0, 0)
    | persistUp i e => exact code (2, i, e, 0, 0, 0)
    | selfTrustUp i e => exact code (3, i, e, 0, 0, 0)
    | selfTrustLo i e => exact code (4, i, e, 0, 0, 0)
    | kellyCalibLo i a b r d => exact code (5, i, a, b, r, d)
    | kellyCalibHi i a b r d => exact code (6, i, a, b, r, d)
    | kellyPseudo i a b => exact code (7, i, a, b, 0, 0)
  · exact code (0, i, 0, 0, 0, 0)

variable [DecidableEq Φ] (fp : FiniteProjectionStream D.stream D.eval)

/-- Concrete constructor with an arbitrary history-dependent model. -/
def publish (propose : ℕ → Market Φ ℚ → Φ → ℚ) : Market Φ ℚ :=
  market fp (fun v _ => D.unit v) (enumerate pool audit) propose

theorem published {w : World} (hw : D.Survives w)
    (propose : ℕ → Market Φ ℚ → Φ → ℚ) :
    Guarantees D pool audit (publish D pool audit fp propose) :=
  guarantees D pool audit hw (market_unit fp (fun v _ => D.unit v) _ propose)
    (market_li fp (fun v _ => D.unit v) _ propose _ (covers pool audit))

/-- The same conclusions on possibly infinite-range payoffs. The algorithm
only needs finite projections for the dated, rounded auxiliary claims. -/
theorem graded_published {w : World} (hw : D.Survives w)
    (bins : FiniteProjectionStream D.stream
      (GradedClaims.quantized D.eval (enumerate pool audit)))
    (propose : ℕ → Market Φ ℚ → Φ → ℚ) :
    Guarantees D pool audit (GradedProposer.market (enumerate pool audit) bins propose) :=
  guarantees D pool audit hw (GradedProposer.market_unit _ bins propose)
    (GradedProposer.market_li _ bins propose (fun v _ => D.unit v) _ (covers pool audit))

variable {m : ℕ} {I : Type*} [Fintype I] (A : Readout Φ m)
  (init : Params m) (tests : ℕ → I → Test Φ)

/-- The learner updates on the supplied training batches. They may differ
from the schedules audited by the firm. -/
def learned : Market Φ ℚ :=
  publish D pool audit fp (fun n _ => A.prices init tests n)

theorem learned_guarantees {w : World} (hw : D.Survives w) :
    Guarantees D pool audit (learned D pool audit fp A init tests) :=
  published D pool audit fp hw _

/-- A relationship can move an untraded claim through shared features.
The transfer there survives even if the entire proposal fails the check. -/
theorem learned_inactive (bounded : A.Bounded) (n : ℕ) (φ : Φ)
    (inactive : φ ∉ tradingFirmClaims (enumerate pool audit) n) :
    learned D pool audit fp A init tests n φ = A.prices init tests n φ := by
  unfold learned publish
  rw [market_inactive _ _ _ _ n φ inactive]
  exact congrFun (clip_eq (A.prices_unit init tests bounded n)) φ

/-- Measure the change in the linear quantity being tested. Corrections on
unrelated claims have zero cost. Signed changes can also cancel. -/
def changeCost (t : Test Φ) (p q : Φ → ℚ) : ℚ :=
  t.weight * (t.quote q - t.quote p) ^ 2

omit [DecidableEq Φ] [Encodable Φ] in
theorem loss_le_change (t : Test Φ) (p q : Φ → ℚ) :
    t.loss q ≤ 2 * t.loss p + 2 * changeCost t p q := by
  have h : t.excess q ^ 2 ≤ 2 * t.excess p ^ 2 + 2 * (t.quote q - t.quote p) ^ 2 := by
    by_cases ok : t.quote q ≤ t.upper
    · rw [Test.excess, max_eq_left (sub_nonpos.mpr ok), zero_pow (by decide : 2 ≠ 0)]
      positivity
    · have hb : t.excess q ≤ t.excess p + (t.quote q - t.quote p) := by
        rw [Test.excess, max_eq_right (sub_nonneg.mpr (le_of_not_ge ok))]
        linarith [show t.quote p - t.upper ≤ t.excess p from le_max_right ..]
      apply (pow_le_pow_left₀ (le_max_left ..) hb 2).trans
      linarith only [sq_nonneg (t.excess p - (t.quote q - t.quote p))]
  unfold Test.loss changeCost
  linarith only [mul_le_mul_of_nonneg_left h t.nonneg]

omit [DecidableEq Φ] [Encodable Φ] in
/-- A finite-horizon bound after arbitrary corrections. In particular take
Q to be the published learner. There is no assumption about which prices
the firm changes or how far, and no assertion that the changes are small. -/
theorem corrected_loss (safe : ∀ n, A.Safe (tests n)) (r : Params m) (hr : InBox r)
    (N : ℕ) (Q : Market Φ ℚ) :
    (∑ n ∈ Finset.range N, ∑ i, (tests n i).loss (Q n)) ≤
      4 * OnlineCoherentCoTraining.sqDist (OnlineCoherentCoTraining.projBox init) r +
      8 * (∑ n ∈ Finset.range N, ∑ i, (tests n i).loss (A.predict r)) +
      2 * ∑ n ∈ Finset.range N, ∑ i,
        changeCost (tests n i) (A.prices init tests n) (Q n) := by
  have h := A.approximate_loss init tests safe r hr N
  calc
    _ ≤ ∑ n ∈ Finset.range N, ∑ i, (2 * (tests n i).loss (A.prices init tests n) +
          2 * changeCost (tests n i) (A.prices init tests n) (Q n)) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => loss_le_change ..
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [h]

end Rati.LogicalInduction.CertifiedTraining
