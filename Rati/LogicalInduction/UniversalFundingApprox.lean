/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFundingApproxBound

/-!
# Strict slack suffices for funding over any Archimedean ordered field

For a chosen overhead L greater than one, increase the cumulative cost
allowance from one toward L by closing half of the remaining gap each
night. Consecutive allowance ratios give the local approximation factors.
Their product stays strictly below L at every finite horizon.

One reserve rule works for every budget and date simultaneously. The
reserve on day n uses quotes through n and evidence strictly before n.
The exact wealth test is equivalent to recovering normalized certificates
at every strictly larger budget, even when the infimum is unattained.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W V : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {G H L : R} {n : ℕ}

namespace FundingSlack

def allowance (L : R) (i : ℕ) : R := L - (L - 1) * (1 / 2 : R) ^ i

def factor (L : R) (i : ℕ) : R := allowance L (i + 1) / allowance L i

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem allowance_zero (L : R) : allowance L 0 = 1 := by simp [allowance]

theorem allowance_step (large : 1 < L) (i : ℕ) : allowance L i < allowance L (i + 1) := by
  have pos := mul_pos (sub_pos.mpr large) (show (0 : R) < (1 / 2 : R) ^ i by positivity)
  unfold allowance
  rw [pow_succ]
  linarith

theorem allowance_pos (large : 1 < L) (i : ℕ) : 0 < allowance L i := by
  induction i with
  | zero => rw [allowance_zero]; exact zero_lt_one
  | succ i ih => exact ih.trans (allowance_step large i)

theorem factor_gt (large : 1 < L) (i : ℕ) : 1 < factor L i :=
  (one_lt_div (allowance_pos large i)).mpr (allowance_step large i)

theorem product (large : 1 < L) (n : ℕ) : balance (factor L) n = allowance L n := by
  induction n with
  | zero => rw [balance_zero, allowance_zero]
  | succ i ih =>
    rw [balance_succ, ih, factor, mul_div_cancel₀ _ (allowance_pos large i).ne']

theorem product_lt (large : 1 < L) (n : ℕ) : balance (factor L) n < L := by
  rw [product large, allowance]
  exact sub_lt_self _ (mul_pos (sub_pos.mpr large) (by positivity))

/-- Select a single reserve path from the overhead and local market data. -/
noncomputable def reserve (W : WorldStream World) (eval : World → Φ → R)
    (P : Market Φ R) (L : R) : ℕ → R :=
  balance (approxRates W eval P (factor L))

omit [IsStrictOrderedRing R] in
theorem reserve_zero (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) (L : R) :
    reserve W eval P L 0 = 1 := balance_zero _

omit [IsStrictOrderedRing R] in
/-- Neither the rest of the evidence nor future prices affect the reserve. -/
theorem reserve_congr (evidence : ∀ i < n, W.atDay i = V.atDay i)
    (quotes : ∀ i ≤ n, P i = Q i) :
    reserve W eval P L n = reserve V eval Q L n := by
  unfold reserve balance
  refine Finset.prod_congr rfl fun i hi => ?_
  have lt := Finset.mem_range.mp hi
  rw [approxRates, approxRates, evidence i lt, quotes i lt.le, quotes (i + 1) lt]

variable [Archimedean R]

theorem funded_zero (ok : Admissible W eval P) (live : ∀ i, (W.atDay i).Nonempty)
    (large : 1 < L) : Funded W eval P (reserve W eval P L) 0 :=
  (approxRates_spec ok live (factor_gt large)).funded_zero ok

/-- The reserve also recovers a guarantee tested only on one date. -/
theorem pays_at (ok : Admissible W eval P) (live : ∀ i, (W.atDay i).Nonempty)
    (large : 1 < L) (one : 1 ≤ G) (cap : GrossAt W eval P n G) :
    PaysAt W eval P n (reserve W eval P L n) (1 / (G * L)) :=
  (approxRates_spec ok live (factor_gt large)).pays_at ok one cap
    (mul_le_mul_of_nonneg_left (product_lt large n).le (zero_le_one.trans one))

theorem funded (ok : Admissible W eval P) (live : ∀ i, (W.atDay i).Nonempty)
    (large : 1 < L) (one : 1 ≤ G) (cap : WealthAt W eval P 0 (G - 1)) :
    Funded W eval P (reserve W eval P L) (1 / (G * L)) :=
  (approxRates_spec ok live (factor_gt large)).funded ok one cap
    (fun i => mul_le_mul_of_nonneg_left (product_lt large i).le (zero_le_one.trans one))

end FundingSlack

theorem WealthAt.admissible (cap : WealthAt W eval P 0 (G - 1)) (one : 1 ≤ G) :
    Admissible W eval P := fun i =>
  (one_day_of_wealth cap (Nat.zero_le i)).respects (sub_nonneg.mpr one)
    (Within.refl _ _ _ (one_div_nonneg.mpr (by linarith)))

/-- The reciprocal gross budget is feasible on each live transition.
The later price respects every ceiling already valid on the earlier date. -/
theorem WealthAt.carry_reciprocal (cap : WealthAt W eval P 0 (G - 1)) (one : 1 ≤ G)
    (live : (W.atDay (n + 1)).Nonempty) :
    Carries (W.atDay n) eval (P n) (P (n + 1)) (1 / G) := by
  have pos := zero_lt_one.trans_le one
  refine ⟨(one_div_pos.mpr pos).le, fun q b low => ?_⟩
  have upper (v) (hv : v ∈ W.atDay (n + 1)) :
      -(G * (value (P n) q - b) + b) ≤ value (eval v) (-q) := by
    have bound := centered_floor_iff.mp (one_day_of_wealth cap (Nat.zero_le n)) q b low
      v (W.anti (Nat.le_succ n) hv)
    rw [sub_add_cancel] at bound
    rw [value_neg, neg_le_neg_iff]
    exact sub_le_iff_le_add.mp bound
  have lim := cap.admissible one _ _ _ upper live
  rw [value_neg, neg_le_neg_iff] at lim
  rw [one_div, inv_mul_eq_div, div_le_iff₀' pos]
  exact sub_le_iff_le_add.mpr lim

/-- On protected paths the local geometric search terminates on every
live transition, even if the algorithm is never told the budget G. -/
theorem WealthAt.hits_grid [Archimedean R] (cap : WealthAt W eval P 0 (G - 1)) (one : 1 ≤ G)
    (live : (W.atDay (n + 1)).Nonempty) {D : R} (large : 1 < D) :
    ∃ j : ℕ, Carries (W.atDay n) eval (P n) (P (n + 1)) (D⁻¹ ^ j) := by
  obtain ⟨j, lt⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (zero_lt_one.trans_le one))
    (inv_lt_one_of_one_lt₀ large)
  have pos := zero_lt_one.trans large
  exact ⟨j, (cap.carry_reciprocal one live).smaller (cap.admissible one n)
    (live.mono (W.anti (Nat.le_succ n))) (by positivity) lt.le⟩

/-- Every strictly larger gross budget has a normalized certificate.
No completeness assumption or restriction on the claim cardinality is needed. -/
theorem WealthAt.funded_of_lt [Archimedean R] (cap : WealthAt W eval P 0 (G - 1))
    (live : ∀ i, (W.atDay i).Nonempty) (one : 1 ≤ G) (slack : G < H) :
    ∃ u, u 0 = 1 ∧ Funded W eval P u (1 / H) := by
  have pos := zero_lt_one.trans_le one
  have cert := FundingSlack.funded (cap.admissible one) live ((one_lt_div pos).mpr slack) one cap
  rw [mul_div_cancel₀ _ pos.ne'] at cert
  exact ⟨_, FundingSlack.reserve_zero .., cert⟩

/-- A family of certificates with arbitrarily small slack gives the
original bound on every realized payoff. -/
theorem wealth_of_funded_slack (one : 1 ≤ G)
    (certs : ∀ H > G, ∃ u, u 0 = 1 ∧ Funded W eval P u (1 / H)) :
    WealthAt W eval P 0 (G - 1) := by
  intro T quiet n risk w hw
  by_contra! gain
  let H := (G + (1 + worldProfit P eval T w n)) / 2
  have large : G < H := by unfold H; linarith
  obtain ⟨u, first, cert⟩ := certs H large
  have pos := zero_lt_one.trans (one.trans_lt large)
  have cap := cert.wealth (one_div_pos.mpr pos)
    (by rw [first]; exact (div_le_one pos).mpr (one.trans large.le))
  rw [first, one_div, one_div, inv_inv] at cap
  have lim := cap T quiet n risk w hw
  unfold H at lim
  linarith

theorem wealth_iff_funded_slack [Archimedean R] (live : ∀ i, (W.atDay i).Nonempty)
    (one : 1 ≤ G) : WealthAt W eval P 0 (G - 1) ↔
      ∀ H > G, ∃ u, u 0 = 1 ∧ Funded W eval P u (1 / H) :=
  ⟨fun cap _ => cap.funded_of_lt live one, wealth_of_funded_slack one⟩

end Rati.LogicalInduction.Universal
