/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecurrentDecisions

/-! # Identifying the conditional magnitude law from binary choices

A query specifies both a signal and a price. Dense coverage of their
product suffices. The learners may operate in separate experiments
with unrelated plans and histories.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω Ω' : Type*} {H K : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {Y : RationalSignal → ℕ → Ω' → Bool}
  {ω : Ω} {η : Ω'}

/-- Every open rectangle interior to the unit square contains a query. -/
def DenseQueries (S : RationalSignal → RationalSignal → Prop) : Prop :=
  ∀ a b c d : ℝ, 0 < a → a < b → b ≤ 1 → 0 < c → c < d → d < 1 →
    ∃ q p, signalValue q ∈ Ioo a b ∧ signalValue p ∈ Ioo c d ∧ S q p

theorem rational_query (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    ∃ q, signalValue q ∈ Ioo a b := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hab
  exact ⟨⟨q, ha.trans hq, hq'.trans_le hb⟩, hq, hq'⟩

theorem rational_price (hc : 0 < c) (hcd : c < d) (hd : d < 1) (y : ℝ) :
    ∃ p, signalValue p ∈ Ioo c d ∧ y ≠ signalValue p := by
  obtain ⟨p, hp⟩ := rational_query hc hcd hd.le
  by_cases he : y = signalValue p
  · obtain ⟨q, hq⟩ := rational_query (hc.trans hp.1) hp.2 hd.le
    exact ⟨q, ⟨hp.1.trans hq.1, hq.2⟩, he.trans_ne hq.1.ne⟩
  exact ⟨p, hp, he⟩

def ShareAnswer (H : RationalSignal → ProbePlan) (X : RationalSignal → ℕ → Ω → Bool)
    (ω : Ω) (μ : Measure ℝ) (K : RationalSignal → ProbePlan)
    (Y : RationalSignal → ℕ → Ω' → Bool) (η : Ω') (ν : Measure ℝ)
    (q p : RationalSignal) :=
  ∃ e, RecurringDecision H X ω μ q p e ∧ RecurringDecision K Y η ν q p e

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hm : μ ProductModel.unitInterval ≠ 0) (hn : ν ProductModel.unitInterval ≠ 0)
include hm hn
variable (hx : IdentifiesCosts H X ω) (hy : IdentifiesCosts K Y η)
include hx hy

theorem DecisionGap.opposite (hg : DecisionGap μ ν a b c d)
    {q p : RationalSignal} (hq : signalValue q ∈ Ioo a b) (hp : signalValue p ∈ Ioo c d) :
    ¬ShareAnswer H X ω μ K Y η ν q p := by
  obtain ⟨hl, hu⟩ := hg.gap _ hq
  have ha := signalValue_mem q
  have he := eventually_cost_lt hm (u := signalValue q) (c := signalValue p)
    (by rw [abs_of_pos ha.1]; exact hl.trans hp.1) (hx.row hm q)
  have hf := eventually_lt_cost hn (u := signalValue q) (c := signalValue p)
    (by rw [abs_of_pos ha.1]; exact hp.2.trans hu) (hy.row hn q)
  rintro ⟨e, h₁, h₂⟩
  exact no_common_decision he hf h₁ h₂

theorem DecisionGap.not_dense (hg : DecisionGap μ ν a b c d) :
    ¬DenseQueries (ShareAnswer H X ω μ K Y η ν) := by
  intro he
  obtain ⟨q, p, hq, hp, hh⟩ :=
    he a b c d hg.signal.1 hg.signal.2.1 hg.signal.2.2 hg.price.1 hg.price.2.1 hg.price.2.2
  exact hg.opposite hm hn hx hy hq hp hh

/-- Equality of the positive magnitude laws is equivalent to having
a common recurrent answer on a dense set of signal-price pairs. -/
theorem dense_answers_iff :
    DenseQueries (ShareAnswer H X ω μ K Y η ν) ↔ positiveLaw μ = positiveLaw ν := by
  constructor
  · intro hh
    by_contra h
    rcases gap_of_distinct_laws hm hn h with ⟨a, b, c, d, hg⟩ | ⟨a, b, c, d, hg⟩
    · exact hg.not_dense hm hn hx hy hh
    refine hg.not_dense hn hm hy hx ?_
    intro a b c d ha hb hc hd he hf
    obtain ⟨q, p, hq, hp, e, h₁, h₂⟩ := hh a b c d ha hb hc hd he hf
    exact ⟨q, p, hq, hp, e, h₂, h₁⟩
  intro he a b c d ha hab hb hc hcd hd
  obtain ⟨q, hq⟩ := rational_query ha hab hb
  obtain ⟨p, hp, hne⟩ := rational_price hc hcd hd (costProfile μ (signalValue q) 0)
  have heq := profile_of_positive_law hm hn (samePositiveLaw_iff.mpr he)
    (signalValue_mem q).1 0
  refine ⟨q, p, hq, hp, _, hx.upper_choice hm q p hne, ?_⟩
  rw [heq] at hne ⊢
  exact hy.upper_choice hn q p hne

theorem answers_identify {S : RationalSignal → RationalSignal → Prop} (hs : DenseQueries S)
    (B : RationalSignal → RationalSignal → Bool)
    (h₁ : ∀ q p, S q p → RecurringDecision H X ω μ q p (B q p))
    (h₂ : ∀ q p, S q p → RecurringDecision K Y η ν q p (B q p)) :
    positiveLaw μ = positiveLaw ν := by
  apply (dense_answers_iff hm hn hx hy).mp
  intro a b c d ha hb hc hd he hf
  obtain ⟨q, p, hq, hp, hh⟩ := hs a b c d ha hb hc hd he hf
  exact ⟨q, p, hq, hp, _, h₁ q p hh, h₂ q p hh⟩

end Rati.SLT.DiscountProbe.ProbePlan
