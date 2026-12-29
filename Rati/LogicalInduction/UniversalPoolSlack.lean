/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFundingApprox

/-!
# Pooling finite price experts with arbitrarily small gross overhead

Fix `L > 1` before observing prices. Each expert's remaining weight
is its prior times its reserve from the approximate discount rule.
At any settlement date the pool gets the prior-weighted sum of the
experts' reciprocal guarantees, divided by that date's allowance.
The allowance starts at one and stays below `L`.

Credits are used only in the proofs. Different experts may earn credit
at different dates. The rule is causal, though the local feasibility
tests need not be computable.
-/

namespace Rati.LogicalInduction.Universal.FundingSlack

variable {Φ World R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fintype ι] {W V : WorldStream World} {eval : World → Φ → R}
  {M N : ι → Market Φ R} {π S : ι → R} {n : ℕ} {L H : R}

/-- The same overhead policy is used for all experts at every date. -/
noncomputable def aggregate (W : WorldStream World) (eval : World → Φ → R)
    (M : ι → Market Φ R) (π : ι → R) (L : R) : Market Φ R :=
  pool M (fun j i => π j * reserve W eval (M j) L i)

omit [IsStrictOrderedRing R] in
/-- At the time of publication the rule needs only the previous
evidence sets and expert prices up to and including today's. -/
theorem aggregate_congr (evidence : ∀ i < n, W.atDay i = V.atDay i)
    (quotes : ∀ j, ∀ i ≤ n, M j i = N j i) :
    aggregate W eval M π L n = aggregate V eval N π L n := by
  have eq (j) := reserve_congr (eval := eval) (L := L) evidence (quotes j)
  funext x
  simp only [aggregate, pool, eq, fun j => quotes j n le_rfl]

variable [Archimedean R]

/-- Even an expert with no positive credit satisfies the settlement
inequality at credit zero. No optimal discount is needed. -/
theorem credit_pays {P : Market Φ R} {a : R} (ok : Admissible W eval P)
    (live : ∀ i, (W.atDay i).Nonempty) (large : 1 < L)
    (room : allowance L n ≤ H) (earned : CreditAt W eval P n a) :
    PaysAt W eval P n (reserve W eval P L n) (a / H) := by
  rcases earned.1.eq_or_lt with zero | pos
  · rw [← zero, zero_div]
    exact (funded_zero ok live large).settle n
  have one : 1 ≤ 1 / a := by rw [le_div_iff₀ pos, one_mul]; exact earned.2.1
  have bound : 1 / a * balance (factor L) n ≤ 1 / a * H := by
    rw [product large]
    exact mul_le_mul_of_nonneg_left room (one_div_pos.mpr pos).le
  simpa only [reserve, div_mul_eq_div_div, one_div, inv_inv] using
    (approxRates_spec ok live (factor_gt large)).pays_at ok one (earned.2.2 pos) bound

/-- Any overhead at least the current allowance suffices, including
`H = allowance L n`. In particular there is no charge on day zero. -/
theorem aggregate_gross_of_le (ok : ∀ j, Admissible W eval (M j))
    (live : ∀ i, (W.atDay i).Nonempty) (large : 1 < L)
    (room : allowance L n ≤ H) (prior : ∀ j, 0 ≤ π j)
    (earned : ∀ j, CreditAt W eval (M j) n (S j)) (pos : 0 < ∑ j, π j * S j) :
    GrossAt W eval (aggregate W eval M π L) n (H * ((∑ j, π j) / (∑ j, π j * S j))) := by
  have eq : (∑ j, π j * (S j / H)) = (∑ j, π j * S j) / H := by
    simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
  have paid : 0 < ∑ j, π j * (S j / H) := by
    rw [eq]
    exact div_pos pos ((allowance_pos large n).trans_le room)
  have cap := pool_gross (fun j => funded_zero (ok j) live large)
    (fun _ => reserve_zero ..) prior (fun j => credit_pays (ok j) live large room (earned j)) paid
  rw [eq, div_div_eq_mul_div, mul_comm _ H, mul_div_assoc] at cap
  exact cap

/-- The credit assignment may be chosen after observing this horizon. -/
theorem aggregate_gross (ok : ∀ j, Admissible W eval (M j))
    (live : ∀ i, (W.atDay i).Nonempty) (large : 1 < L) (prior : ∀ j, 0 ≤ π j)
    (earned : ∀ j, CreditAt W eval (M j) n (S j)) (pos : 0 < ∑ j, π j * S j) :
    GrossAt W eval (aggregate W eval M π L) n (L * ((∑ j, π j) / (∑ j, π j * S j))) := by
  have bound := (product_lt large n).le
  rw [product large] at bound
  exact aggregate_gross_of_le ok live large bound prior earned pos

/-- A uniform lower bound on total credit gives an all-horizon wealth
bound. The witnesses may differ across settlement dates. -/
theorem aggregate_wealth_of_settlements {B : R} (ok : ∀ j, Admissible W eval (M j))
    (live : ∀ i, (W.atDay i).Nonempty) (large : 1 < L) (prior : ∀ j, 0 ≤ π j)
    (pos : 0 < B) (earned : ∀ n, ∃ S : ι → R,
      (∀ j, CreditAt W eval (M j) n (S j)) ∧ B ≤ ∑ j, π j * S j) :
    WealthAt W eval (aggregate W eval M π L) 0 (L * ((∑ j, π j) / B) - 1) := by
  intro T _ n risk w hw
  obtain ⟨s, credit, bound⟩ := earned n
  have cap := aggregate_gross ok live large prior credit (pos.trans_le bound)
  refine le_sub_iff_add_le'.mpr ((cap T risk w hw).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ => prior j) pos bound)
    (zero_le_one.trans large.le)

/-- Simultaneous reciprocal credits for the whole path. The overhead
multiplies gross capital before deducting the initial unit. -/
theorem aggregate_wealth (ok : ∀ j, Admissible W eval (M j))
    (live : ∀ i, (W.atDay i).Nonempty) (large : 1 < L) (prior : ∀ j, 0 ≤ π j)
    (earned : ∀ j, Credit W eval (M j) (S j)) (pos : 0 < ∑ j, π j * S j) :
    WealthAt W eval (aggregate W eval M π L) 0 (L * ((∑ j, π j) / (∑ j, π j * S j)) - 1) :=
  aggregate_wealth_of_settlements ok live large prior pos fun n =>
    ⟨S, fun j => ⟨(earned j).1, (earned j).2.1, fun h => ((earned j).2.2 h).gross n⟩, le_rfl⟩

/-- With normalized priors, it suffices that at each horizon some
expert of prior at least `a` has gross cap `G` at that horizon. -/
theorem aggregate_winner {a G : R} (ok : ∀ j, Admissible W eval (M j))
    (live : ∀ i, (W.atDay i).Nonempty) (large : 1 < L) (prior : ∀ j, 0 ≤ π j)
    (total : ∑ j, π j = 1) (pos : 0 < a) (one : 1 ≤ G)
    (wins : ∀ n, ∃ j, a ≤ π j ∧ GrossAt W eval (M j) n G) :
    WealthAt W eval (aggregate W eval M π L) 0 (L * (G / a) - 1) := by
  classical
  have hg := zero_lt_one.trans_le one
  have credit (n) : ∃ S : ι → R, (∀ j, CreditAt W eval (M j) n (S j)) ∧
      a / G ≤ ∑ j, π j * S j := by
    obtain ⟨j, share, cap⟩ := wins n
    refine ⟨fun k => if k = j then 1 / G else 0, fun k => ?_, ?_⟩
    · by_cases h : k = j
      · subst k
        simp only [↓reduceIte]
        exact ⟨(one_div_pos.mpr hg).le, (div_le_one hg).mpr one,
          fun _ => by simpa only [one_div, inv_inv] using cap⟩
      simp [h, CreditAt]
    simpa [mul_ite, div_eq_mul_inv] using div_le_div_of_nonneg_right share hg.le
  have cap := aggregate_wealth_of_settlements ok live large prior (div_pos pos hg) credit
  rwa [total, one_div, inv_div] at cap

/-- A single protected expert gives the usual inverse-prior guarantee
with a freely chosen multiplicative overhead on gross wealth. -/
theorem aggregate_one {j : ι} {G : R} (ok : ∀ j, Admissible W eval (M j))
    (live : ∀ i, (W.atDay i).Nonempty) (large : 1 < L) (prior : ∀ j, 0 ≤ π j)
    (total : ∑ j, π j = 1) (pj : 0 < π j) (one : 1 ≤ G)
    (cap : WealthAt W eval (M j) 0 (G - 1)) :
    WealthAt W eval (aggregate W eval M π L) 0 (L * (G / π j) - 1) :=
  aggregate_winner ok live large prior total pj one fun n => ⟨j, le_rfl, cap.gross n⟩

end Rati.LogicalInduction.Universal.FundingSlack
