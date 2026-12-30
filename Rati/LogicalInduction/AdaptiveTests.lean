/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveGraded
import Rati.LogicalInduction.CertifiedTraining

/-!
# Choosing the next logical test from the published mistakes

Each critic is registered before trading. Its next test may depend on earlier
published prices. Neither the test nor its leverage can branch on today's
candidate. Today's prices enter the stake through the continuous excess.
When a test is proved later, the bound still charges for all open exposure.
-/

namespace Rati.LogicalInduction.AdaptiveTests

open Adaptive Existence MovingClaims UnconditionalSuite

variable {Φ World Report : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

/-- Select an inequality, including the stake multiplier, from a strict prefix. -/
abbrev Audit (Φ : Type*) := (n : ℕ) → (Fin n → Φ → ℚ) → Test Φ

def selected (audit : Audit Φ) (P : Market Φ ℚ) (n : ℕ) : Test Φ :=
  audit n (fun i => P i.val)

/-- Only the nth entry of a test schedule affects its nth orders. -/
def critic (audit : Audit Φ) : Policy Φ where
  day n h := (Test.strategy (fun _ => audit n h)).day n
  causal n h := (Test.strategy (fun _ => audit n h)).causal n

theorem freeze_critic (audit : Audit Φ) (P : Market Φ ℚ) :
    (critic audit).freeze P = Test.strategy (selected audit P) := rfl

theorem selected_agree (audit : Audit Φ) {P Q : Market Φ ℚ} {n : ℕ}
    (h : ∀ d < n, P d = Q d) : selected audit P n = selected audit Q n :=
  congrArg (audit n) (funext fun i : Fin n => h i.val i.isLt)

variable (base : ℕ → Policy Φ) (audits : ℕ → Audit Φ)

/-- A precommitted interleaving. A critic keeps its index across branch changes. -/
def bank (i : ℕ) : Policy Φ :=
  if i % 2 = 0 then critic (audits (i / 2)) else base (i / 2)

theorem bank_even (k : ℕ) : bank base audits (2*k) = critic (audits k) := by
  simp [bank]

theorem bank_odd (k : ℕ) : bank base audits (2*k+1) = base k := by
  rw [bank, ite_eq_right (by omega), show (2*k+1)/2 = k by omega]

abbrev Protected (W : WorldStream World) (eval : World → Φ → ℚ) (P : Market Φ ℚ) :=
  IsLogicalInductorStream W eval (Set.range (fun k => (bank base audits k).toTrader P)) P

theorem admitted (P : Market Φ ℚ) (k : ℕ) :
    Test.strategy (selected (audits k) P) ∈ (frozenClass (bank base audits) P).strategies := by
  exact ⟨2*k, by rw [freeze, bank_even, freeze_critic]⟩

/-- No price-independent bound on the size or number of the unsettled tests
is required. The exposure bound is on the actual published history. -/
theorem delayed {P : Market Φ ℚ} (live : ∀ n, (W.atDay n).Nonempty)
    (li : Protected base audits W eval P) (k : ℕ) (reveal : ℕ → ℕ) (risk : ℕ → ℚ)
    (early : ∀ n, ∀ w ∈ W.atDay n, (selected (audits k) P n).quote (eval w) ≤
      (selected (audits k) P n).upper + risk n)
    (valid : ∀ n, ∀ w ∈ W.atDay (reveal n), (selected (audits k) P n).quote (eval w) ≤
      (selected (audits k) P n).upper)
    {B : ℚ} (budget : ∀ N, Test.exposure (selected (audits k) P) P reveal risk N ≤ B) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N+1), (selected (audits k) P n).loss (P n) ≤ C := by
  unfold Protected at li
  rw [← frozenClass_eq] at li
  exact Test.delayed_bounded_loss live li _ reveal risk early valid budget
    (admitted base audits P k)

theorem bounded {P : Market Φ ℚ} (live : ∀ n, (W.atDay n).Nonempty)
    (li : Protected base audits W eval P) (k : ℕ)
    (valid : ∀ n, ∀ w ∈ W.atDay n, (selected (audits k) P n).quote (eval w) ≤
      (selected (audits k) P n).upper) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N+1), (selected (audits k) P n).loss (P n) ≤ C := by
  unfold Protected at li
  rw [← frozenClass_eq] at li
  exact Test.bounded_loss live li _ valid (admitted base audits P k)

variable (D : Evidence World Φ Report) (pool : CountableSection4Pool Φ)

/-- The original pool implications and the cumulative losses of the actual
selections hold on the very same price trajectory. Certificates are needed
only for the tests selected along the trajectory under consideration. -/
theorem guarantees [Countable Φ] {P : Market Φ ℚ} {w : World}
    (hw : D.Survives w) (hp : ∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1)
    (cover : ∀ S ∈ (poolEfficiencyClass pool).strategies, ∃ k, base k = Policy.ofStrategy S)
    (li : Protected base audits D.stream D.eval P) :
    CertifiedTraining.Guarantees D pool (fun k => selected (audits k) P) P := by
  apply CertifiedTraining.guarantees D pool _ hw hp
  rintro T ⟨S, (hs | ⟨k, rfl⟩), rfl⟩
  · obtain ⟨k, hk⟩ := cover S hs
    exact li _ ⟨2*k+1, by simp only [bank_odd, hk]; rfl⟩
  · exact li _ ⟨2*k, by simp only [bank_even]; rfl⟩

theorem exists_market [Countable Φ] {w : World} (hw : D.Survives w) :
    ∃ P, CertifiedTraining.Guarantees D pool (fun k => selected (audits k) P) P := by
  obtain ⟨e, he⟩ := (poolEfficiencyClass pool).countable_cover
  let policies := fun k => Policy.ofStrategy (e k)
  obtain ⟨P, hp, li⟩ := AdaptiveGraded.exists_market (bank policies audits)
    (W := D.stream) (eval := D.eval) (fun v _ => D.unit v)
  refine ⟨P, guarantees policies audits D pool hw hp ?_ li⟩
  intro s hs
  obtain ⟨k, rfl⟩ := he s hs
  exact ⟨k, rfl⟩

variable [Encodable Φ]

/-- Use the previous static enumerator, with the adaptive critics occupying
the even positions in the new firm's enumeration. -/
def witnesses (k : ℕ) : Policy Φ :=
  Policy.ofStrategy (CertifiedTraining.enumerate pool (fun _ _ => ⟨[], 0, 0, le_rfl⟩) k)

theorem covers : ∀ S ∈ (poolEfficiencyClass pool).strategies,
    ∃ k, witnesses pool k = Policy.ofStrategy S := by
  intro S hS
  obtain ⟨k, rfl⟩ := CertifiedTraining.covers pool (fun _ _ => ⟨[], 0, 0, le_rfl⟩) S (Or.inl hS)
  exact ⟨k, rfl⟩

variable [DecidableEq Φ] (propose : ℕ → Market Φ ℚ → Φ → ℚ)

theorem published {w : World} (hw : D.Survives w)
    (fp : FiniteProjectionStream D.stream D.eval) :
    let P := Adaptive.market fp (fun v _ => D.unit v) (bank (witnesses pool) audits) propose
    CertifiedTraining.Guarantees D pool (fun k => selected (audits k) P) P :=
  guarantees (witnesses pool) audits D pool hw
    (Adaptive.market_unit fp (fun v _ => D.unit v) (bank (witnesses pool) audits) propose)
    (covers pool)
    (Adaptive.market_li fp (fun v _ => D.unit v) _ propose)

theorem graded_published {w : World} (hw : D.Survives w)
    (fp : FiniteProjectionStream D.stream (AdaptiveGraded.payout D.eval)) :
    let P := AdaptiveGraded.market (bank (witnesses pool) audits) fp propose
    CertifiedTraining.Guarantees D pool (fun k => selected (audits k) P) P :=
  guarantees (witnesses pool) audits D pool hw
    (AdaptiveGraded.market_unit (bank (witnesses pool) audits) fp propose) (covers pool)
    (AdaptiveGraded.market_li _ fp propose (fun v _ => D.unit v))

end Rati.LogicalInduction.AdaptiveTests
