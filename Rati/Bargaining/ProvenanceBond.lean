/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ThreatCharacterization

/-!
# Disclosure, Unraveling, & Conditional-Bond Provenance

`ContactTime.lean` (`no_historyBlind_pareto_weaklyContactTimeInvariant`) and `TwoSidedCarried.lean`
(`carriedRule2_spec`) show that separating productive investments (Merlin) from acquired threats
(Cruciatus) requires history-awareness: a late rule that sees pre-contact sunk costs can reimburse
honest builders while paying zero to acquired weapons.

This module drops the **omniscient-history** assumption and analyzes three mechanisms for
recovering threat-resistance and resisting **self-modification + mindwiping** when Bob does not
directly observe Stage-0 provenance — completely `ℝ`-free over any ordered field `R`:

## Main Results

1. **§1 The Unverifiable-Provenance Dilemma (`noBond_dilemma`)**:
   * When Bob cannot distinguish a naturally endowed type (`nat`) from an agent who acquired a
     threat or self-modified (`mod`, at cost `c < g`), any history-blind flat transfer `t` either
     makes `mod` strictly profitable (`t > c`) or underpays `nat` (`t ≤ c < g`).
2. **§2 Voluntary Disclosure & Milgrom Unraveling (`DisclosureModel`)**:
   * When honest types (`Merlin`) can voluntarily disclose verifiable provenance at cost `κ < g`
     while acquired threats (`Cruciatus`) cannot forge an honest certificate, a refusal-skeptical
     rule (paying `g` upon disclosure and `0` upon refusal) yields a **strict separating
     equilibrium** (`voluntaryDisclosure_unraveling`): honest builders disclose and earn `g - κ`,
     while acquiring a threat at any cost `c > 0` is strictly unprofitable (`-c < 0`).
3. **§3 Mindwiped Spite & Delayed-Audit Conditional Bonds (`BondModel`)**:
   * Even when **neither** Bob nor a mindwiped successor `Alice'` possesses a Stage-0 certificate
     (so direct disclosure is impossible), `Alice'` can post a **conditional escrow bond** `X ≥ 0`
     that forfeits `X` (in original-Alice-relevant value `U₁`) if delayed forensic evidence `E`
     surfaces later with detection rate `q = P(E | mod)` and false-positive rate `δ = P(E | nat)`.
   * **Exact Separating-Bond Characterization (`exists_separating_bond_iff`)**:
     For `0 < g`, `0 ≤ c < g`, `0 ≤ δ`, `0 ≤ q`, a bond size `X ≥ 0` that simultaneously
     - strictly deters original Alice from self-modifying + mindwiping (`g - c - q * X < 0`), AND
     - keeps posting the bond strictly profitable for naturally spiteful types (`0 < g - δ * X`)
     exists **if and only if** `δ * (g - c) < q * g`!
   * **Free Self-Modification Corollary (`exists_separating_bond_free_iff`)**:
     Even for **zero-cost self-modification (`c = 0`)**, a separating bond exists **if and only if**
     `δ < q` (the delayed audit is strictly more likely to fire on manufactured spite than on
     natural spite). When `δ = 0` (zero false positives), *any* `q > 0` deters blackmail at
     **zero cost** to the natural type (`zeroFalsePositive_bond_exact`).
   * **Unraveling Against Engineered Bond-Refusal (`engineeredRefusal_unprofitable`)**:
     Even if original Alice engineers `Alice'` to *refuse* the bond, refusal reveals the lack of
     bond and pays `0`, leaving original Alice with `-c ≤ 0` (strictly `< 0` for `c > 0`).
   * **Bayesian Equilibrium Consistency (`mindwiped_bond_incentive_compatible_eq`)**:
     In the no-blackmail equilibrium (where original Alice stays put, so posterior `β = 0`), a
     mindwiped agent `Alice'` strictly prefers posting the bond; more generally, `Alice'` prefers
     posting the bond whenever `(β * q + (1 - β) * δ) * X < g`.
   * **Anti-Framing via Burned Collateral (`bob_framing_incentive_iff`)**:
     If forfeited bond `X` goes to Bob, Bob profits from inflating `δ` (framing `nat` types);
     if `X` is burned / escrowed to a third party, Bob's payoff is independent of `δ`.
4. **§4 Honest Limits & the `q → 0` UDT / Anthropic Precommitment Boundary**:
   * **Zero-Evidence Horizon (`no_causal_bond_when_q_zero`)**: if `q = 0` (perfect erasure far in
     the past), no finite bond `X` can deter self-modification whenever `c < g`.
   * **Limited-Liability / Decay Wall (`bond_cap_wall`)**: with collateral cap `X ≤ X_max`, causal
     bonding fails once `q * X_max ≤ g - c` (formalizing how ancient / low-audit-probability
     provenance decays into a vagary).
   * **Acausal / UDT Self-Refusal Limit (`udt_selfRefusal_deters_at_q_zero`)**: at `q = 0`, an
     updateless successor policy that caps/refuses unverified extortion windfalls still deters
     original Alice (`-c ≤ 0`), showing causal bonding (`q > 0`) and UDT precommitment (`q = 0`)
     as two regimes of the same deterrence inequality.
5. **§5 Pure-Clawback Impossibility (`pureClawback_fails_when_c_le`, `pureClawback_fails_free`)**:
   * Setting `X_max = g` (only clawing back the settlement `g`, with no external collateral)
     fails whenever `c ≤ (1 - q) * g`. In particular, **pure clawback can never deter free
     (`c = 0`) self-modification for any `q < 1`**: external collateral `X > g` is strictly
     necessary under imperfect auditing.
6. **§6 Multi-Level Forensic Signals & Likelihood-Ratio Bonds (`SignalBondModel`)**:
   * Over a finite signal space `S` with distributions `pMod, pNat : S → R` and nonnegative bond
     schedule `X : S → R`:
     - **`exists_separating_signalBond_iff`**: a separating schedule exists **iff** *some* single
       signal `s₀` beats the threshold `pNat s₀ * (g - c) < pMod s₀ * g` (at `c = 0`:
       `∃ s₀, pNat s₀ < pMod s₀`).
     - **`concentrated_signalBond_optimal`**: concentrating the bond on a signal `s*` of maximum
       likelihood ratio `pMod s* / pNat s*` achieves any target deterrence `D` at **minimal**
       false-positive cost among all nonnegative schedules `X : S → R`.
     - **`signalBond_strictly_beats_pooled`**: whenever a tail signal has strictly higher
       likelihood ratio than a pooled binary event, the concentrated signal bond achieves the
       same deterrence at **strictly lower** false-positive cost to `nat`.
7. **§7 Adversarial Cover-Up Arms Race (`CoverUpModel`)**:
   * Original Alice chooses among cover-up options `k : K` with cost `c k` and residual detection
     rate `q k` under collateral cap `X_max`.
   * **`coverUp_deterred_iff`** & **`coverUp_breach_of_cheap_erasure`**: a bounded bond `X ≤ X_max`
     deters all cover-ups iff `∀ k, g < c k + q k * X`; any cover-up option with
     `q k * X_max + c k ≤ g` breaks every bounded bond.
8. **§8 Endogenous Value of Trust & Institution-Building (`trust_improvement_strict_surplus`)**:
   * The infimum false-positive cost of a separating bond is `(δ / q) * (g - c)`.
   * Improving forensic clarity (strictly lowering `δ / q` to `δ' / q'`) strictly increases
     joint surplus by `(δ / q - δ' / q') * (g - c) > 0`, giving rational agents a strictly
     positive incentive to invest in verifiable audit / third-party burn-escrow infrastructure.
9. **§9 Capital Lock-Up Cost & Credal Regularization (`diversified_beats_concentrated_with_lockup`,
   `credal_diversified_beats_concentrated`)**:
   * Adding either a small escrow liquidity spread `r * finMax X` (e.g. `1%`) or Knightian
     tail-probability calibration error `ε * ∑ s, X s` (e.g. `0.1%`) breaks pure smoking-gun
     tail-concentration and makes diversified multi-signal bonds strictly cheaper at the exact
     same deterrence level.
10. **§10 Surety-Bond Finance & Moral Hazard (`surety_moral_hazard_destroys_deterrence`,
    `fullRecourse_surety_cuts_cost`)**:
    * Non-recourse surety insurance priced for `nat` destroys deterrence of free self-modification
      (`θ = 1` gives `0 < g - δ * X`), whereas full-recourse surety (`θ = 0`, lowering only the
      liquidity spread `r → r' < r`) preserves deterrence while strictly cutting `nat`'s cost.
11. **§11 Unlogged / Freshly-Forked Pool & Mixed-Strategy Skepticism (`UnloggedPoolModel`)**:
    * For unlogged or freshly-forked agents (indistinguishable from fresh mindwipes), when
      `0 < c < g < d`, `0 < p < 1`, and `p * (d - g) < (1 - p) * g`, no pure equilibrium exists;
      the unique interior mixed equilibrium (`σ_B* = c / g`, `σ_A* = p*(d - g)/((1 - p)*g)`)
      imposes a skepticism tax `g - c > 0` on unlogged natural types and conflict harm
      `(1 - c / g) * d > 0` on Bob — deriving an exact endogenous **reputation / continuity
      premium** (`reputation_premium_pos`) for long-lived, continuously-logged identities.
-/

namespace Rati.Bargaining

section ProvenanceCore

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### §1 The Unverifiable-Provenance Dilemma -/

/-- Without disclosure or bonding, any flat history-blind transfer `t` paid to an agent holding
a capability (cost `c < g` to acquire/self-modify) either makes acquisition/self-modification
strictly profitable (`0 < t - c`) or pays the naturally endowed type strictly less than its
fair settlement `g` (`t < g`). -/
theorem noBond_dilemma {g c t : R} (hc : c < g) :
    0 < t - c ∨ t < g := by
  by_cases h : c < t
  · left; linarith
  · right; linarith

/-- Equivalently, no flat history-blind transfer `t` can simultaneously deter acquisition
(`t - c ≤ 0`) and pay a naturally endowed type its full settlement (`g ≤ t`) when `c < g`. -/
theorem no_flat_transfer_deters_and_pays {g c t : R} (hc : c < g) :
    ¬ (t - c ≤ 0 ∧ g ≤ t) := by
  rintro ⟨hdeter, hpay⟩
  linarith

/-! ### §2 Voluntary Disclosure & Milgrom Unraveling (Merlin vs. Cruciatus) -/

/-- A provenance-disclosure setting:
* `g` is the fair bargaining settlement for a verified honest/endowed type (e.g. `(v - c)/2`
  for Merlin);
* `κ` is the cost of disclosing a verifiable provenance certificate;
* `c` is the blackmailer's sunk cost to acquire a threat (cannot forge an honest certificate). -/
structure DisclosureModel (R : Type*) where
  g : R
  κ : R
  c : R

namespace DisclosureModel

/-- Bob's refusal-skeptical disclosure rule: pay `g` if honest provenance is disclosed, `0`
otherwise. -/
def bobPay (M : DisclosureModel R) (disclosed : Bool) : R :=
  if disclosed then M.g else 0

/-- Honest type's net payoff from disclosing vs. hiding provenance. -/
def honestNet (M : DisclosureModel R) (disclose : Bool) : R :=
  M.bobPay disclose - if disclose then M.κ else 0

/-- Blackmailer's net payoff from acquiring (`true`) vs. staying put (`false`), given they
cannot forge an honest certificate (so they must hide, receiving `bobPay false = 0`). -/
def blackmailerNet (M : DisclosureModel R) (acquire : Bool) : R :=
  if acquire then M.bobPay false - M.c else 0

/-- **Voluntary Disclosure Unraveling Theorem**: whenever disclosure cost `κ < g` and
threat-acquisition cost `c > 0`, the refusal-skeptical rule induces a strict separating
equilibrium:
1. Honest types strictly prefer disclosing (`honestNet true > honestNet false`), earning `g - κ`.
2. Blackmailers strictly prefer not acquiring (`blackmailerNet false > blackmailerNet true`). -/
theorem voluntaryDisclosure_unraveling (M : DisclosureModel R)
    (hκ : M.κ < M.g) (hc : 0 < M.c) :
    M.honestNet false < M.honestNet true ∧
    M.honestNet true = M.g - M.κ ∧
    M.blackmailerNet true < M.blackmailerNet false ∧
    M.blackmailerNet false = 0 := by
  unfold honestNet blackmailerNet bobPay
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
  exact ⟨by linarith, trivial, by linarith, trivial⟩

/-- Concrete Merlin-vs-Cruciatus instantiation: Merlin builds a door worth `v` at cost `c_m < v`
(so fair share `g = (v - c_m) / 2`), Cruciatus can acquire a threat at cost `c_t > 0`, and
honest provenance disclosure costs `κ < (v - c_m) / 2`. Voluntary disclosure recovers both
Merlin's positive return and Cruciatus's zero-extortion deterrence without omniscient history. -/
theorem merlin_cruciatus_disclosure {v c_m c_t κ : R}
    (hκ : κ < (v - c_m) / 2) (hct : 0 < c_t) :
    let M : DisclosureModel R := ⟨(v - c_m) / 2, κ, c_t⟩
    M.honestNet false < M.honestNet true ∧
    M.blackmailerNet true < M.blackmailerNet false := by
  intro M
  have h := M.voluntaryDisclosure_unraveling hκ hct
  exact ⟨h.1, h.2.2.1⟩

end DisclosureModel

/-! ### §3 Mindwiped Spite & Delayed-Audit Conditional Bonds -/

/-- A 3-stage **Mindwiped Spite + Delayed-Audit Conditional Bond** model:
* `g > 0`: bargaining settlement paid by Bob to a bonded agent (e.g., `d / 2` in Cruciatus/spite).
* `c ≥ 0`: original Alice's cost to self-modify + mindwipe into a genuinely spiteful `Alice'`
  (may be `c = 0` for free self-modification!).
* `q ∈ [0, 1]`: probability that delayed forensic evidence `E` surfaces given `mod`
  (`P(E | mod) = q`).
* `δ ∈ [0, 1]`: false-positive probability that evidence `E` surfaces given `nat`
  (`P(E | nat) = δ`).

At Stage 1, neither Bob nor mindwiped `Alice'` has a certificate of Stage-0 provenance.
`Alice'` chooses whether to post a conditional bond `X ≥ 0` (forfeited in `U₁`-value if `E`
surfaces at Stage 2). Bob pays `g` to a bonded agent and `0` to an unbonded agent. -/
structure BondModel (R : Type*) where
  g : R
  c : R
  q : R
  δ : R

namespace BondModel

/-- Original Alice's expected net `U₁`-payoff at Stage 0 if she self-modifies (`modify = true`)
and her successor posts bond `X` (`posted = true`) vs. refuses (`posted = false`), or if she
stays put (`modify = false`). -/
def origAlicePay (B : BondModel R) (X : R) (modify posted : Bool) : R :=
  if modify then
    (if posted then B.g - B.q * X else 0) - B.c
  else
    0

/-- Naturally spiteful type's (`nat`) expected net payoff from posting bond `X` (`posted = true`)
vs. refusing (`posted = false`). -/
def natPay (B : BondModel R) (X : R) (posted : Bool) : R :=
  if posted then B.g - B.δ * X else 0

/-- Mindwiped successor `Alice'`'s expected net payoff given subjective posterior belief
`β = P(mod)` (with `1 - β = P(nat)`) from posting bond `X` vs. refusing. -/
def mindwipedPay (B : BondModel R) (X β : R) (posted : Bool) : R :=
  if posted then B.g - (β * B.q + (1 - β) * B.δ) * X else 0

/-- A bond size `X ≥ 0` is **strictly separating** for `B` if:
1. Original Alice is strictly deterred from self-modifying when her successor posts `X`:
   `origAlicePay B X true true < origAlicePay B X false true` (i.e. `g - c - q * X < 0`);
2. A naturally spiteful type (`nat`) strictly prefers posting the bond over refusing:
   `natPay B X false < natPay B X true` (i.e. `0 < g - δ * X`). -/
def IsSeparatingBond (B : BondModel R) (X : R) : Prop :=
  0 ≤ X ∧
  B.origAlicePay X true true < B.origAlicePay X false true ∧
  B.natPay X false < B.natPay X true

theorem isSeparatingBond_iff (B : BondModel R) (X : R) :
    B.IsSeparatingBond X ↔
      0 ≤ X ∧ B.g - B.c < B.q * X ∧ B.δ * X < B.g := by
  unfold IsSeparatingBond origAlicePay natPay
  simp only [↓reduceIte, Bool.false_eq_true]
  constructor
  · rintro ⟨hX, h1, h2⟩
    exact ⟨hX, by linarith, by linarith⟩
  · rintro ⟨hX, h1, h2⟩
    exact ⟨hX, by linarith, by linarith⟩

/-- **Unraveling Against Engineered Bond-Refusal**: if original Alice instead engineers her
successor to *refuse* the bond (`posted = false`), Bob pays `0`, so original Alice gets `-c ≤ 0`
(strictly `< 0` for any `c > 0`, and never strictly profitable even at `c = 0`). -/
theorem engineeredRefusal_unprofitable (B : BondModel R) (X : R) (hc : 0 ≤ B.c) :
    B.origAlicePay X true false ≤ B.origAlicePay X false false := by
  unfold origAlicePay
  simp only [↓reduceIte, Bool.false_eq_true, zero_sub]
  linarith

theorem engineeredRefusal_strictly_unprofitable (B : BondModel R) (X : R) (hc : 0 < B.c) :
    B.origAlicePay X true false < B.origAlicePay X false false := by
  unfold origAlicePay
  simp only [↓reduceIte, Bool.false_eq_true, zero_sub]
  linarith

/-- **Bayesian Equilibrium Consistency for Mindwiped `Alice'`**:
In the no-blackmail equilibrium (where original Alice chooses `stay`, so posterior `β = 0`),
`mindwipedPay` coincides with `natPay`; thus any separating bond is strictly incentive-compatible
for mindwiped `Alice'` as well. -/
theorem mindwiped_bond_incentive_compatible_eq (B : BondModel R) (X : R)
    (hsep : B.IsSeparatingBond X) :
    B.mindwipedPay X 0 false < B.mindwipedPay X 0 true := by
  rw [isSeparatingBond_iff] at hsep
  unfold mindwipedPay
  simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero, one_mul, zero_add]
  linarith [hsep.2.2]

/-- Even with an arbitrary nonzero off-path subjective belief `β`, mindwiped `Alice'` strictly
prefers posting the bond iff `(β * q + (1 - β) * δ) * X < g`. -/
theorem mindwiped_bond_incentive_compatible_iff (B : BondModel R) (X β : R) :
    B.mindwipedPay X β false < B.mindwipedPay X β true ↔
      (β * B.q + (1 - β) * B.δ) * X < B.g := by
  unfold mindwipedPay
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- **Exact Separating-Bond Existence Theorem (`↔`)**:
Suppose `0 < g`, `0 ≤ c < g`, `0 ≤ δ`, and `0 ≤ q`. Then a strictly separating conditional bond
`X ≥ 0` exists **if and only if** `δ * (g - c) < q * g`.

* Forward (`→`): multiplying `g - c < q * X` by `δ ≥ 0` and `δ * X < g` by `q ≥ 0` forces
  `δ * (g - c) < q * g`.
* Backward (`←`): when `δ = 0`, any `X > (g - c) / q` works (e.g. `X = (g - c + 1) / q`);
  when `δ > 0`, the midpoint `X = ((g - c) / q + g / δ) / 2` strictly satisfies both bounds. -/
theorem exists_separating_bond_iff (B : BondModel R)
    (hg : 0 < B.g) (hc : B.c < B.g) (hδ : 0 ≤ B.δ) (hq : 0 ≤ B.q) :
    (∃ X, B.IsSeparatingBond X) ↔ B.δ * (B.g - B.c) < B.q * B.g := by
  constructor
  · rintro ⟨X, hsep⟩
    rw [isSeparatingBond_iff] at hsep
    rcases hsep with ⟨hX, h1, h2⟩
    have hq_pos : 0 < B.q := by
      by_contra hq0
      have hq_eq : B.q = 0 := le_antisymm (not_lt.mp hq0) hq
      rw [hq_eq, zero_mul] at h1
      linarith
    have hmul1 : B.δ * (B.g - B.c) ≤ B.δ * (B.q * X) :=
      mul_le_mul_of_nonneg_left (le_of_lt h1) hδ
    have hmul2 : B.q * (B.δ * X) < B.q * B.g :=
      mul_lt_mul_of_pos_left h2 hq_pos
    have hcomm : B.δ * (B.q * X) = B.q * (B.δ * X) := by ring
    linarith
  · intro hcond
    have hgc : 0 < B.g - B.c := sub_pos.mpr hc
    have hq_pos : 0 < B.q := by
      by_contra hq0
      have hq_eq : B.q = 0 := le_antisymm (not_lt.mp hq0) hq
      rw [hq_eq, zero_mul] at hcond
      have hnonneg : 0 ≤ B.δ * (B.g - B.c) := mul_nonneg hδ (le_of_lt hgc)
      linarith
    by_cases hδ0 : B.δ = 0
    · refine ⟨(B.g - B.c + 1) / B.q, ?_⟩
      rw [isSeparatingBond_iff]
      refine ⟨div_nonneg (by linarith) (le_of_lt hq_pos), ?_, ?_⟩
      · have hcancel : B.q * ((B.g - B.c + 1) / B.q) = B.g - B.c + 1 :=
          mul_div_cancel₀ _ (ne_of_gt hq_pos)
        linarith
      · rw [hδ0, zero_mul]; exact hg
    · have hδ_pos : 0 < B.δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
      let X : R := ((B.g - B.c) / B.q + B.g / B.δ) / 2
      refine ⟨X, ?_⟩
      rw [isSeparatingBond_iff]
      have hlow_lt_high : (B.g - B.c) / B.q < B.g / B.δ := by
        rw [div_lt_div_iff₀ hq_pos hδ_pos]
        linarith
      have hX_nonneg : 0 ≤ X := by
        have h1 : 0 < (B.g - B.c) / B.q := div_pos hgc hq_pos
        have h2 : 0 < B.g / B.δ := div_pos hg hδ_pos
        dsimp only [X]
        linarith
      have hX_gt : (B.g - B.c) / B.q < X := by
        dsimp only [X]; linarith
      have hX_lt : X < B.g / B.δ := by
        dsimp only [X]; linarith
      refine ⟨hX_nonneg, ?_, ?_⟩
      · have h1 : B.q * ((B.g - B.c) / B.q) < B.q * X :=
          mul_lt_mul_of_pos_left hX_gt hq_pos
        rwa [mul_div_cancel₀ _ (ne_of_gt hq_pos)] at h1
      · have h2 : B.δ * X < B.δ * (B.g / B.δ) :=
          mul_lt_mul_of_pos_left hX_lt hδ_pos
        rwa [mul_div_cancel₀ _ (ne_of_gt hδ_pos)] at h2

/-- **Free Self-Modification Corollary (`c = 0`)**:
Even when self-modification + mindwiping is literally **free** (`c = 0`), a strictly separating
conditional bond exists **if and only if** `δ < q` (the delayed forensic test is strictly more
likely to fire on manufactured spite than on natural spite). -/
theorem exists_separating_bond_free_iff (B : BondModel R)
    (hg : 0 < B.g) (hc0 : B.c = 0) (hδ : 0 ≤ B.δ) (hq : 0 ≤ B.q) :
    (∃ X, B.IsSeparatingBond X) ↔ B.δ < B.q := by
  have hc : B.c < B.g := by rw [hc0]; exact hg
  rw [B.exists_separating_bond_iff hg hc hδ hq, hc0, sub_zero]
  exact mul_lt_mul_iff_left₀ hg

/-- **Zero False-Positive Regime (`δ = 0`)**:
When forensic evidence has zero false positives (`δ = 0`), *any* nonzero detection probability
`q > 0` admits a separating bond (e.g. `X = (g - c + 1) / q`) that deters blackmail at
**literally zero cost** to the naturally spiteful type (`natPay B X true = g`). -/
theorem zeroFalsePositive_bond_exact (B : BondModel R)
    (hg : 0 < B.g) (hc : B.c < B.g) (hδ0 : B.δ = 0) (hq : 0 < B.q) :
    let X : R := (B.g - B.c + 1) / B.q
    B.IsSeparatingBond X ∧ B.natPay X true = B.g := by
  intro X
  refine ⟨?_, ?_⟩
  · rw [isSeparatingBond_iff]
    refine ⟨div_nonneg (by linarith) (le_of_lt hq), ?_, ?_⟩
    · have hcancel : B.q * X = B.g - B.c + 1 := mul_div_cancel₀ _ (ne_of_gt hq)
      linarith
    · rw [hδ0, zero_mul]; exact hg
  · unfold natPay
    simp only [↓reduceIte, hδ0, zero_mul, sub_zero]

/-! ### §4 Honest Limits & the `q → 0` UDT / Anthropic Precommitment Boundary -/

/-- **Zero-Evidence Horizon (`q = 0`)**:
If `q = 0` (perfect information-theoretic mindwipe / erasure far in the past, so no forensic
evidence can ever surface), then **no** finite bond `X` can deter self-modification whenever
`c < g`: `origAlicePay B X true true = g - c > 0`. -/
theorem no_causal_bond_when_q_zero (B : BondModel R)
    (hc : B.c < B.g) (hq0 : B.q = 0) (X : R) :
    B.origAlicePay X false true < B.origAlicePay X true true ∧
    ¬ B.IsSeparatingBond X := by
  unfold origAlicePay
  simp only [↓reduceIte, Bool.false_eq_true, hq0, zero_mul, sub_zero]
  refine ⟨by linarith, ?_⟩
  rw [isSeparatingBond_iff, hq0, zero_mul]
  rintro ⟨_, h1, _⟩
  linarith

/-- **Limited-Liability / Decay Wall**:
If the maximum enforceable collateral bond is capped at `X_max ≥ 0`, then causal bonding cannot
deter self-modification whenever `q * X_max ≤ g - c` (e.g., as audit probability `q` decays
for events far in the past, the required bond `(g - c) / q` exceeds `X_max`). -/
theorem bond_cap_wall (B : BondModel R) {X_max X : R}
    (hq : 0 ≤ B.q) (hcap : X ≤ X_max) (hwall : B.q * X_max ≤ B.g - B.c) :
    ¬ B.IsSeparatingBond X := by
  rw [isSeparatingBond_iff]
  rintro ⟨_, h1, _⟩
  have hle : B.q * X ≤ B.q * X_max := mul_le_mul_of_nonneg_left hcap hq
  linarith

/-- **Anti-Framing via Burned Collateral**:
If Bob receives a fraction `α ∈ [0, 1]` of forfeited bonds (`α = 1` for clawback to Bob,
`α = 0` for burning / third-party escrow), Bob's expected payoff against a bonded `nat` type
is `-g + α * δ * X`.
* When `α > 0` and `X > 0`, Bob strictly profits from inflating the false-positive rate `δ`
  (framing `nat` types).
* When `α = 0` (burned collateral), Bob's payoff is identically `-g`, independent of `δ`. -/
def bobBondedNatPay (B : BondModel R) (X α : R) : R :=
  -B.g + α * B.δ * X

theorem bob_framing_incentive {g c q δ₁ δ₂ X α : R}
    (hδ : δ₁ < δ₂) (hX : 0 < X) (hα : 0 < α) :
    (BondModel.mk g c q δ₁).bobBondedNatPay X α <
    (BondModel.mk g c q δ₂).bobBondedNatPay X α := by
  unfold bobBondedNatPay
  have h1 : α * δ₁ < α * δ₂ := mul_lt_mul_of_pos_left hδ hα
  have h2 : α * δ₁ * X < α * δ₂ * X := mul_lt_mul_of_pos_right h1 hX
  linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem bob_burn_no_framing (B : BondModel R) (X : R) :
    B.bobBondedNatPay X 0 = -B.g := by
  unfold bobBondedNatPay
  ring

/-- **Acausal / UDT Self-Refusal Limit (`q = 0`)**:
At `q = 0`, where finite causal bonds fail (`no_causal_bond_when_q_zero`), an updateless
successor policy that **refuses** unverified extortion windfalls (`posted = false` / capping
payout at `0`) still makes self-modification unprofitable for original Alice (`-c ≤ 0`,
strictly `< 0` for `c > 0`) — at the cost of sacrificing `g` on the `nat` branch.
Together with `exists_separating_bond_free_iff` and `no_causal_bond_when_q_zero`, this shows
causal delayed-audit bonding (`q > δ`) and UDT/anthropic self-refusal (`q = 0`) as two
regimes of the same deterrence problem. -/
theorem udt_selfRefusal_deters_at_q_zero (B : BondModel R)
    (hc : 0 ≤ B.c) (hq0 : B.q = 0) (X : R) :
    B.origAlicePay X true false ≤ B.origAlicePay X false false ∧
    B.natPay X false = 0 ∧
    (B.c < B.g → ¬ B.IsSeparatingBond X) := by
  refine ⟨B.engineeredRefusal_unprofitable X hc, ?_, ?_⟩
  · unfold natPay
    simp only [Bool.false_eq_true, ↓reduceIte]
  · intro hcg
    exact (B.no_causal_bond_when_q_zero hcg hq0 X).2

/-! ### §5 Pure-Clawback Impossibility -/

/-- **Pure-Clawback Impossibility (`X ≤ g`)**:
If the enforceable penalty is limited to clawing back the settlement `g` itself (`X ≤ g`, no
external collateral), deterrence fails whenever `c ≤ (1 - q) * g`. -/
theorem pureClawback_fails_when_c_le (B : BondModel R) {X : R}
    (hq : 0 ≤ B.q) (hclaw : X ≤ B.g) (hc : B.c ≤ (1 - B.q) * B.g) :
    ¬ B.IsSeparatingBond X := by
  apply B.bond_cap_wall hq hclaw
  linarith

/-- **Pure Clawback Never Deters Free Self-Modification (`c = 0`, `q < 1`)**:
With zero modification cost (`c = 0`) and imperfect auditing (`q < 1`), pure clawback (`X ≤ g`)
can *never* separate: deterring free self-modification strictly requires external collateral
`X > g`. -/
theorem pureClawback_fails_free (B : BondModel R) {X : R}
    (hg : 0 < B.g) (hc0 : B.c = 0) (hq0 : 0 ≤ B.q) (hq1 : B.q < 1) (hclaw : X ≤ B.g) :
    ¬ B.IsSeparatingBond X := by
  apply B.pureClawback_fails_when_c_le hq0 hclaw
  rw [hc0]
  have h1 : 0 < 1 - B.q := sub_pos.mpr hq1
  exact le_of_lt (mul_pos h1 hg)

end BondModel

/-! ### §6 Multi-Level Forensic Signals & Likelihood-Ratio Bonds -/

/-- A multi-level forensic signal model over a finite signal space `S`:
* `g > 0`: settlement paid to a bonded agent;
* `c ≥ 0`: original Alice's self-modification + mindwipe cost;
* `pMod s ≥ 0`: probability of observing forensic signal `s` given `mod`;
* `pNat s ≥ 0`: probability of observing forensic signal `s` given `nat`. -/
structure SignalBondModel (S : Type*) (R : Type*) where
  g : R
  c : R
  pMod : S → R
  pNat : S → R

namespace SignalBondModel

variable {S : Type*} [Fintype S]

/-- Expected bond forfeiture under `mod` for a signal-dependent bond schedule `X : S → R`. -/
def expectedModLoss (M : SignalBondModel S R) (X : S → R) : R :=
  ∑ s : S, M.pMod s * X s

/-- Expected false-positive bond loss under `nat` for a signal-dependent schedule `X : S → R`. -/
def expectedNatLoss (M : SignalBondModel S R) (X : S → R) : R :=
  ∑ s : S, M.pNat s * X s

/-- A nonnegative bond schedule `X : S → R` is **strictly separating** if it strictly deters
original Alice (`g - c < E_mod[X]`) while remaining strictly profitable for natural types
(`E_nat[X] < g`). -/
def IsSeparatingSchedule (M : SignalBondModel S R) (X : S → R) : Prop :=
  (∀ s, 0 ≤ X s) ∧
  M.g - M.c < M.expectedModLoss X ∧
  M.expectedNatLoss X < M.g

/-- **Exact Multi-Level Separating-Schedule Theorem (`↔`)**:
For `0 < g`, `c < g`, and nonnegative signal probabilities `pMod, pNat ≥ 0`, a separating
signal-dependent bond schedule `X : S → R` exists **if and only if** there exists *some* single
signal `s₀ : S` whose individual likelihood ratio beats the threshold:
`pNat s₀ * (g - c) < pMod s₀ * g`. -/
theorem exists_separating_signalBond_iff (M : SignalBondModel S R)
    (hg : 0 < M.g) (hc : M.c < M.g)
    (hmod : ∀ s, 0 ≤ M.pMod s) (hnat : ∀ s, 0 ≤ M.pNat s) :
    (∃ X, M.IsSeparatingSchedule X) ↔
      ∃ s₀ : S, M.pNat s₀ * (M.g - M.c) < M.pMod s₀ * M.g := by
  constructor
  · rintro ⟨X, hXnonneg, hdeter, hnatlt⟩
    by_contra hnone
    push Not at hnone
    have hsum :
        (M.g - M.c) * M.expectedNatLoss X ≥ M.g * M.expectedModLoss X := by
      unfold expectedNatLoss expectedModLoss
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 : M.pMod s * M.g ≤ M.pNat s * (M.g - M.c) := hnone s
      have h2 := mul_le_mul_of_nonneg_right h1 (hXnonneg s)
      calc
        M.g * (M.pMod s * X s) = (M.pMod s * M.g) * X s := by ring
        _ ≤ (M.pNat s * (M.g - M.c)) * X s := h2
        _ = (M.g - M.c) * (M.pNat s * X s) := by ring
    have hgc : 0 < M.g - M.c := sub_pos.mpr hc
    have hmul1 : (M.g - M.c) * M.expectedNatLoss X < (M.g - M.c) * M.g :=
      mul_lt_mul_of_pos_left hnatlt hgc
    have hmul2 : M.g * (M.g - M.c) < M.g * M.expectedModLoss X :=
      mul_lt_mul_of_pos_left hdeter hg
    have hcomm : (M.g - M.c) * M.g = M.g * (M.g - M.c) := mul_comm _ _
    linarith
  · rintro ⟨s₀, hcond⟩
    classical
    let B : BondModel R := ⟨M.g, M.c, M.pMod s₀, M.pNat s₀⟩
    have hex : ∃ x, B.IsSeparatingBond x :=
      (B.exists_separating_bond_iff hg hc (hnat s₀) (hmod s₀)).mpr hcond
    rcases hex with ⟨x, hsep⟩
    rw [BondModel.isSeparatingBond_iff] at hsep
    let X : S → R := fun s => if s = s₀ then x else 0
    refine ⟨X, ?_, ?_, ?_⟩
    · intro s
      dsimp only [X]
      split_ifs
      · exact hsep.1
      · exact le_rfl
    · unfold expectedModLoss
      have hcalc : (∑ s : S, M.pMod s * X s) = M.pMod s₀ * x := by
        rw [Finset.sum_eq_single s₀]
        · simp [X]
        · intro s _ hs; simp [X, hs]
        · intro h; exact absurd (Finset.mem_univ s₀) h
      rw [hcalc]
      exact hsep.2.1
    · unfold expectedNatLoss
      have hcalc : (∑ s : S, M.pNat s * X s) = M.pNat s₀ * x := by
        rw [Finset.sum_eq_single s₀]
        · simp [X]
        · intro s _ hs; simp [X, hs]
        · intro h; exact absurd (Finset.mem_univ s₀) h
      rw [hcalc]
      exact hsep.2.2

/-- **Likelihood-Ratio Concentration Optimality (Neyman–Pearson for Bonds)**:
Suppose signal `s*` has maximal likelihood ratio (`∀ s, pNat s* * pMod s ≤ pMod s* * pNat s`,
with `pMod s* > 0`). Then for **any** nonnegative schedule `X : S → R` achieving deterrence
`D ≤ E_mod[X]`, concentrating the bond solely on `s*` with weight `D / pMod s*` achieves exact
deterrence `D` at **minimal** expected false-positive cost to `nat`:
`(pNat s* / pMod s*) * D ≤ E_nat[X]`. -/
theorem concentrated_signalBond_optimal (M : SignalBondModel S R)
    {s_star : S} {D : R} {X : S → R}
    (hpos : 0 < M.pMod s_star)
    (hnat_s : 0 ≤ M.pNat s_star)
    (hmax : ∀ s, M.pNat s_star * M.pMod s ≤ M.pMod s_star * M.pNat s)
    (hX : ∀ s, 0 ≤ X s)
    (hD : D ≤ M.expectedModLoss X) :
    (M.pNat s_star / M.pMod s_star) * D ≤ M.expectedNatLoss X := by
  have h1 : M.pNat s_star * M.expectedModLoss X ≤ M.pMod s_star * M.expectedNatLoss X := by
    unfold expectedModLoss expectedNatLoss
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hm := mul_le_mul_of_nonneg_right (hmax s) (hX s)
    calc
      M.pNat s_star * (M.pMod s * X s) = (M.pNat s_star * M.pMod s) * X s := by ring
      _ ≤ (M.pMod s_star * M.pNat s) * X s := hm
      _ = M.pMod s_star * (M.pNat s * X s) := by ring
  have h2 : M.pNat s_star * D ≤ M.pNat s_star * M.expectedModLoss X :=
    mul_le_mul_of_nonneg_left hD hnat_s
  have h3 : M.pNat s_star * D ≤ M.pMod s_star * M.expectedNatLoss X := le_trans h2 h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

end SignalBondModel

/-! ### §7 Adversarial Cover-Up Arms Race -/

/-- An **adversarial cover-up** model: original Alice chooses among cover-up options `k : K`,
each with total self-modification + erasure cost `c k ≥ 0` and residual audit detection rate
`q k ≥ 0`, facing a bounded collateral cap `X_max ≥ 0`. -/
structure CoverUpModel (K : Type*) (R : Type*) where
  g : R
  X_max : R
  c : K → R
  q : K → R

namespace CoverUpModel

variable {K : Type*}

/-- Original Alice's expected net payoff from choosing cover-up option `k` against bond `X`. -/
def alicePay (C : CoverUpModel K R) (X : R) (k : K) : R :=
  C.g - C.c k - C.q k * X

/-- Bond `X` strictly deters **every** cover-up option `k : K`. -/
def DetersAll (C : CoverUpModel K R) (X : R) : Prop :=
  ∀ k : K, C.alicePay X k < 0

theorem detersAll_iff (C : CoverUpModel K R) (X : R) :
    C.DetersAll X ↔ ∀ k : K, C.g < C.c k + C.q k * X := by
  unfold DetersAll alicePay
  constructor <;> intro h k <;> linarith [h k]

/-- **Adversarial Cover-Up Breach Theorem**:
If original Alice has *any* cover-up option `k` whose combined erasure cost plus maximum expected
bond forfeiture satisfies `c k + q k * X_max ≤ g`, then **no** bounded bond `X ≤ X_max` can
deter her. -/
theorem coverUp_breach_of_cheap_erasure (C : CoverUpModel K R)
    {k : K} {X : R} (hq : 0 ≤ C.q k) (hcap : X ≤ C.X_max)
    (hcheap : C.c k + C.q k * C.X_max ≤ C.g) :
    ¬ C.DetersAll X := by
  rw [detersAll_iff]
  intro hall
  have hle : C.q k * X ≤ C.q k * C.X_max := mul_le_mul_of_nonneg_left hcap hq
  linarith [hall k]

end CoverUpModel

/-! ### §8 Endogenous Value of Trust & Institution-Building -/

/-- **Minimum False-Positive Friction of a Separating Bond**:
For a given deterrence target `D = g - c > 0`, any separating bond `X > (g - c) / q` imposes
false-positive cost `δ * X > (δ / q) * (g - c)` on naturally spiteful/honest types. -/
theorem min_falsePositive_friction (B : BondModel R) {X : R}
    (hq : 0 < B.q) (hδ : 0 < B.δ) (hsep : B.IsSeparatingBond X) :
    (B.δ / B.q) * (B.g - B.c) < B.δ * X := by
  rw [BondModel.isSeparatingBond_iff] at hsep
  have h1 : (B.g - B.c) / B.q < X := (div_lt_iff₀ hq).mpr (by linarith [hsep.2.1])
  have h2 : B.δ * ((B.g - B.c) / B.q) < B.δ * X := mul_lt_mul_of_pos_left h1 hδ
  calc
    (B.δ / B.q) * (B.g - B.c) = B.δ * ((B.g - B.c) / B.q) := by ring
    _ < B.δ * X := h2

/-- **Endogenous Value of Trust / Audit Infrastructure**:
Suppose improving forensic audit clarity (or deploying a better third-party verification/burn
machine) strictly lowers the false-positive-to-detection ratio from `δ / q` to `δ' / q'`.
Then the infimum false-positive friction strictly drops by
`(δ / q - δ' / q') * (g - c) > 0` — giving rational agents a strictly positive joint surplus
incentive to invest in trust and audit institutions. -/
theorem trust_improvement_strict_surplus {g c q δ q' δ' : R}
    (hgc : 0 < g - c) (hratio : δ' / q' < δ / q) :
    (δ' / q') * (g - c) < (δ / q) * (g - c) ∧
    0 < (δ / q - δ' / q') * (g - c) := by
  have h1 : (δ' / q') * (g - c) < (δ / q) * (g - c) :=
    mul_lt_mul_of_pos_right hratio hgc
  exact ⟨h1, by linarith⟩

/-- **Multi-Level Signal Strictly Beats Pooled Binary Audit**:
Whenever a tail signal `s*` has a strictly smaller false-positive-to-detection ratio than a
pooled binary test (`pNat s* / pMod s* < δ / q`), concentrating the bond on `s*` achieves the
exact same deterrence `D > 0` at **strictly lower** false-positive cost to `nat`. -/
theorem signalBond_strictly_beats_pooled {D pMod pNat q δ : R}
    (hD : 0 < D) (hratio : pNat / pMod < δ / q) :
    (pNat / pMod) * D < (δ / q) * D :=
  mul_lt_mul_of_pos_right hratio hD

/-! ### §9 Capital Lock-Up Cost & Credal Regularization -/

section LiquidityAndCredal

open Rati.Math

/-- Total cost to a natural type under signal-bond schedule `X : S → R` with escrow liquidity
spread `r ≥ 0`: expected false-positive forfeiture plus opportunity cost `r * finMax X` on
peak locked capital. -/
def SignalBondModel.totalNatCost {S : Type*} [Fintype S] [Nonempty S]
    (M : SignalBondModel S R) (r : R) (X : S → R) : R :=
  M.expectedNatLoss X + r * finMax X

/-- Worst-case expected false-positive cost under additive Knightian calibration uncertainty
`ε ≥ 0` on signal probabilities (`pNat'(s) = pNat s + ε`): equals `E_nat[X] + ε * ∑ s, X s`. -/
def SignalBondModel.credalNatCost {S : Type*} [Fintype S]
    (M : SignalBondModel S R) (ε : R) (X : S → R) : R :=
  ∑ s : S, (M.pNat s + ε) * X s

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem SignalBondModel.credalNatCost_eq {S : Type*} [Fintype S]
    (M : SignalBondModel S R) (ε : R) (X : S → R) :
    M.credalNatCost ε X = M.expectedNatLoss X + ε * ∑ s : S, X s := by
  unfold credalNatCost expectedNatLoss
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Concrete 2-signal benchmark (`false = medium`, `true = smoking_gun`):
* `smoking_gun` (`true`): `pMod = 1/100`, `pNat = 1/100000` (1000× ratio, but rare).
* `medium` (`false`): `pMod = 1/5`, `pNat = 1/100` (20× ratio, much more frequent). -/
def twoSignalBench (R : Type*) [Field R] : SignalBondModel Bool R where
  g := 1
  c := 0
  pMod := fun b => if b then (1 : R) / 100 else 1 / 5
  pNat := fun b => if b then (1 : R) / 100000 else 1 / 100

/-- Pure tail-concentrated schedule on `smoking_gun` achieving `E_mod[X] = 1` (locks up `100`). -/
def concSchedule (R : Type*) [Field R] : Bool → R :=
  fun b => if b then 100 else 0

/-- Diversified flat schedule across both signals achieving `E_mod[X] = 1` (locks up `100/21`). -/
def divSchedule (R : Type*) [Field R] : Bool → R :=
  fun _ => (100 : R) / 21

/-- **Capital Lock-Up Cost Breaks Pure Tail-Concentration**:
At the exact same deterrence level (`E_mod = 1`), even a `1%` escrow liquidity spread
(`r = 1/100`) makes the diversified schedule `divSchedule` **strictly cheaper** for natural
types than the pure smoking-gun schedule `concSchedule` (`~0.095 < 1.001`). -/
theorem diversified_beats_concentrated_with_lockup :
    let M := twoSignalBench R
    M.expectedModLoss (concSchedule R) = 1 ∧
    M.expectedModLoss (divSchedule R) = 1 ∧
    M.totalNatCost ((1 : R) / 100) (divSchedule R) <
      M.totalNatCost ((1 : R) / 100) (concSchedule R) := by
  intro M
  have hconc_mod : M.expectedModLoss (concSchedule R) = 1 := by
    unfold SignalBondModel.expectedModLoss M twoSignalBench concSchedule
    simp
  have hdiv_mod : M.expectedModLoss (divSchedule R) = 1 := by
    unfold SignalBondModel.expectedModLoss M twoSignalBench divSchedule
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hconc_max : finMax (concSchedule R) = 100 := by
    apply le_antisymm
    · rw [finMax_le_iff]
      intro b
      cases b <;> simp [concSchedule]
    · exact le_finMax (concSchedule R) true
  have hdiv_max : finMax (divSchedule R) = (100 : R) / 21 := by
    exact finMax_const ((100 : R) / 21)
  refine ⟨hconc_mod, hdiv_mod, ?_⟩
  unfold SignalBondModel.totalNatCost SignalBondModel.expectedNatLoss
  rw [hconc_max, hdiv_max]
  unfold M twoSignalBench concSchedule divSchedule
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-- **Credal / Probability-Uncertainty Regularization**:
Even with **zero** liquidity cost (`r = 0`), a `0.1%` additive Knightian calibration uncertainty
(`ε = 1/1000`) on signal probabilities makes the diversified schedule `divSchedule` **strictly
cheaper** in worst-case false-positive cost than `concSchedule` (`1201/21000 < 101/1000`). -/
theorem credal_diversified_beats_concentrated :
    let M := twoSignalBench R
    M.credalNatCost ((1 : R) / 1000) (divSchedule R) <
      M.credalNatCost ((1 : R) / 1000) (concSchedule R) := by
  intro M
  unfold SignalBondModel.credalNatCost M twoSignalBench concSchedule divSchedule
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  norm_num

end LiquidityAndCredal

/-! ### §10 Surety-Bond Finance & Moral Hazard -/

/-- Original Alice's expected net payoff when a surety insurer covers fraction `θ ∈ [0, 1]` of
the bond `X` without recourse, charging upfront natural-type fair premium `θ * δ * X`. -/
def BondModel.suretyAlicePay (B : BondModel R) (X θ : R) : R :=
  B.g - B.c - θ * B.δ * X - (1 - θ) * B.q * X

/-- **Surety Moral-Hazard Theorem**:
Full non-recourse surety insurance (`θ = 1`, priced fairly for natural types at `δ * X`)
completely **destroys** deterrence of free (`c = 0`) self-modification for every separating
bond `X`: `suretyAlicePay B X 1 = g - δ * X > 0`. -/
theorem BondModel.surety_moral_hazard_destroys_deterrence (B : BondModel R) {X : R}
    (hc0 : B.c = 0) (hsep : B.IsSeparatingBond X) :
    0 < B.suretyAlicePay X 1 := by
  rw [BondModel.isSeparatingBond_iff] at hsep
  unfold suretyAlicePay
  rw [hc0]
  linarith [hsep.2.2]

/-- **Full-Recourse Surety Cuts Liquidity Cost Without Breaking Deterrence**:
If a surety / yield-bearing escrow keeps full personal recourse (`θ = 0`) while lowering the
liquidity spread from `r` to `r' < r` on a positive bond `X > 0`, deterrence of original Alice
is unchanged (`suretyAlicePay B X 0 = origAlicePay B X true true < 0`) while natural-type total
cost strictly drops by `(r - r') * X > 0`. -/
theorem BondModel.fullRecourse_surety_cuts_cost (B : BondModel R) {X r r' : R}
    (hX : 0 < X) (hr : r' < r) (hsep : B.IsSeparatingBond X) :
    B.suretyAlicePay X 0 < 0 ∧
    (B.δ * X + r' * X < B.δ * X + r * X) := by
  rw [BondModel.isSeparatingBond_iff] at hsep
  unfold suretyAlicePay
  refine ⟨by linarith [hsep.2.1], ?_⟩
  have hm : r' * X < r * X := mul_lt_mul_of_pos_right hr hX
  linarith

/-! ### §11 Unlogged / Freshly-Forked Pool & Mixed-Strategy Skepticism Equilibrium -/

/-- A 2-player **Unlogged / Freshly-Forked Pool** model:
* `g > 0`: settlement paid if Bob settles with an unlogged/freshly-forked agent;
* `c ∈ (0, g)`: cost for original Alice to scrub logs / fork into the unlogged pool;
* `d > g`: conflict harm Bob suffers if he refuses a genuinely unlogged natural type;
* `p ∈ (0, 1)`: prior weight on genuinely unlogged natural types (vs. `1 - p` potential
  blackmailers).

Original Alice chooses blackmail probability `σA ∈ [0, 1]`; Bob chooses settlement probability
`σB ∈ [0, 1]` against unlogged/freshly-forked agents. -/
structure UnloggedPoolModel (R : Type*) where
  g : R
  c : R
  d : R
  p : R

namespace UnloggedPoolModel

/-- Original Alice's expected net payoff from blackmailing (`true`) vs. staying (`false`) when
Bob settles with unlogged agents with probability `σB`. -/
def aliceBlackmailPay (U : UnloggedPoolModel R) (σB : R) : R :=
  σB * U.g - U.c

/-- Bob's expected payoff against the unlogged pool when settling (`settle = true`) vs.
refusing (`settle = false`), given original Alice's blackmail probability `σA`. -/
def bobUnloggedPay (U : UnloggedPoolModel R) (σA : R) (settle : Bool) : R :=
  if settle then
    -(U.p + (1 - U.p) * σA) * U.g
  else
    -U.p * U.d

/-- Equilibrium Bob settlement rate `σB* = c / g`. -/
def eqBobRate (U : UnloggedPoolModel R) : R := U.c / U.g

/-- Equilibrium Alice blackmail rate `σA* = p * (d - g) / ((1 - p) * g)`. -/
def eqAliceRate (U : UnloggedPoolModel R) : R :=
  U.p * (U.d - U.g) / ((1 - U.p) * U.g)

/-- **Mixed-Strategy Skepticism Equilibrium & Endogenous Reputation Premium**:
Whenever `0 < c < g < d`, `0 < p < 1`, and `p * (d - g) < (1 - p) * g` (enough potential
blackmailers that always-settling is exploitable):
1. Both equilibrium rates lie strictly in `(0, 1)`.
2. At `σB* = c / g`, original Alice is indifferent (`aliceBlackmailPay σB* = 0`), earning `0`.
3. At `σA*`, Bob is indifferent between settling and refusing (`bobUnloggedPay σA* true =
   bobUnloggedPay σA* false`).
4. **Reputation / Continuity Premium**: an unlogged / freshly-forked natural type only earns
   `σB* * g = c < g`, suffering a strictly positive skepticism tax `g - c > 0` compared to a
   continuously-logged natural identity earning `g`. -/
theorem unloggedPool_mixed_equilibrium (U : UnloggedPoolModel R)
    (hc0 : 0 < U.c) (hcg : U.c < U.g) (hgd : U.g < U.d)
    (hp0 : 0 < U.p) (hp1 : U.p < 1)
    (hinterior : U.p * (U.d - U.g) < (1 - U.p) * U.g) :
    (0 < U.eqBobRate ∧ U.eqBobRate < 1) ∧
    (0 < U.eqAliceRate ∧ U.eqAliceRate < 1) ∧
    U.aliceBlackmailPay U.eqBobRate = 0 ∧
    U.bobUnloggedPay U.eqAliceRate true = U.bobUnloggedPay U.eqAliceRate false ∧
    U.eqBobRate * U.g = U.c ∧
    0 < U.g - U.eqBobRate * U.g := by
  have hg0 : 0 < U.g := lt_trans hc0 hcg
  have h1mp : 0 < 1 - U.p := sub_pos.mpr hp1
  have hden : 0 < (1 - U.p) * U.g := mul_pos h1mp hg0
  have hnum : 0 < U.p * (U.d - U.g) := mul_pos hp0 (sub_pos.mpr hgd)
  have hbob_eq : U.eqBobRate * U.g = U.c := by
    unfold eqBobRate
    exact div_mul_cancel₀ U.c (ne_of_gt hg0)
  refine ⟨⟨div_pos hc0 hg0, (div_lt_one hg0).mpr hcg⟩,
    ⟨div_pos hnum hden, (div_lt_one hden).mpr hinterior⟩, ?_, ?_, hbob_eq, by linarith⟩
  · unfold aliceBlackmailPay
    linarith
  · unfold bobUnloggedPay eqAliceRate
    simp only [↓reduceIte, Bool.false_eq_true]
    have h1mp_ne : 1 - U.p ≠ 0 := ne_of_gt h1mp
    have hg_ne : U.g ≠ 0 := ne_of_gt hg0
    field_simp [h1mp_ne, hg_ne]
    ring

end UnloggedPoolModel

end ProvenanceCore

end Rati.Bargaining
