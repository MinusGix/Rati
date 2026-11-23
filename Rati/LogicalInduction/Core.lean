/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Market

/-!
# Core Theorems of Generalized Logical Induction

This module proves the flagship epistemic properties of Logical Inductors purely algebraically
over an arbitrary Archimedean ordered ring/field (such as `ℚ`), with zero classical real analysis:

1. **Continuous-Ramp Linear Constraints (`eventually_linear_le_cts`, `eventually_linear_ge_cts`)**:
   Matches `arXiv:1609.03543` over a time-varying `WorldStream W` (`PC(D_n)`) using continuous
   piecewise-linear ramp traders (`ctsIndGt`), compatible with `MarketMaker` and Paradox Resistance.
2. **Master Linear-Constraint Convergence & Epistemic Corollaries** (`eventually_bounds`,
   `provability_induction`, `disproof_convergence`, `coherence_negation`, `coherence_implication`,
   `coherence_inclusion_exclusion`, `coherence_affine_expectation`).
3. **Buy-Low / Sell-High Oscillation Trader & Cauchy Convergence of Beliefs (`no_oscillation`,
   `belief_cauchy`)**: Every bounded claim's price sequence `n ↦ P n φ` is Cauchy over `ℚ` (or
   any Archimedean ordered field).
-/

namespace Rati.LogicalInduction

/-! ### Continuous-Ramp Linear Constraints over `WorldStream` -/

section ContinuousLinear

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Continuous-Ramp Linear Upper Bound over a `WorldStream` (`arXiv:1609.03543` §4.1/§4.5)**:
If starting at day `t`, every plausible world `w ∈ W.atDay n` satisfies
`port.sum (fun φ q => q * eval w φ) ≤ bound` (and `W.limit` is nonempty), and `P` is a logical
inductor against continuous shifted ramp traders, then for every `ε > 0`, eventually
`port.sum (fun φ q => q * P n φ) < bound + ε`. -/
theorem eventually_linear_le_cts
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (port : Portfolio Φ R) (bound : R) (t : ℕ)
    (hworld : ∀ n ≥ t, ∀ w ∈ W.atDay n, port.sum (fun φ q => q * eval w φ) ≤ bound)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (port.sum (fun φ q => q * P n φ)) (bound + ε / 2))
        (-port)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, port.sum (fun φ q => q * P n φ) < bound + ε := by
  by_contra hnot
  push Not at hnot
  rcases hW with ⟨w₀, hw₀⟩
  let δ : R := ε / 2
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let score : ℕ → R := fun n => port.sum (fun φ q => q * P n φ)
  let T : Trader Φ R :=
    shiftTrader t (scaledTrader (fun n => ctsIndGt δ (score n) (bound + δ)) (-port))
  have hexp : ExploitsStream W eval P T := by
    refine exploitsStream_of_nonneg_and_inf_gain hw₀ hε ?_ ?_
    · intro n w hw
      unfold dayProfit T shiftTrader
      split_ifs with hnt
      · unfold scaledTrader
        rw [portfolioProfit_smul, portfolioProfit_neg, portfolioProfit_eq_sub, neg_sub]
        have hwt_nn : 0 ≤ ctsIndGt δ (score n) (bound + δ) := ctsIndGt_nonneg _ _ _
        by_cases hpos : 0 < ctsIndGt δ (score n) (bound + δ)
        · have hgt : bound + δ < score n := lt_of_ctsIndGt_pos hδ hpos
          have hw' : port.sum (fun φ q => q * eval w φ) ≤ bound := hworld n hnt w hw
          have hdiff : 0 ≤ score n - port.sum (fun φ q => q * eval w φ) := by linarith
          exact mul_nonneg hwt_nn hdiff
        · have hzero : ctsIndGt δ (score n) (bound + δ) = 0 := le_antisymm (not_lt.mp hpos) hwt_nn
          simp [hzero]
      · simp
    · intro N
      obtain ⟨n, hn, hsc⟩ := hnot (max N t)
      have hnt : t ≤ n := le_trans (le_max_right N t) hn
      have hN : N ≤ n := le_trans (le_max_left N t) hn
      refine ⟨n, hN, ?_⟩
      unfold dayProfit T shiftTrader scaledTrader
      simp only [hnt, ↓reduceIte]
      rw [portfolioProfit_smul, portfolioProfit_neg, portfolioProfit_eq_sub, neg_sub]
      have hge : bound + δ + δ ≤ score n := by dsimp [δ]; linarith
      rw [ctsIndGt_eq_one_of_ge hδ hge, one_mul]
      have hw' : port.sum (fun φ q => q * eval w₀ φ) ≤ bound :=
        hworld n hnt w₀ (W.limit_subset n hw₀)
      linarith
  exact hLI T hmem hexp

/-- **Continuous-Ramp Linear Lower Bound over a `WorldStream`**: Dual of
`eventually_linear_le_cts`. -/
theorem eventually_linear_ge_cts
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (port : Portfolio Φ R) (bound : R) (t : ℕ)
    (hworld : ∀ n ≥ t, ∀ w ∈ W.atDay n, bound ≤ port.sum (fun φ q => q * eval w φ))
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader t
      (scaledTrader (fun n => ctsIndLt (ε / 2) (port.sum (fun φ q => q * P n φ)) (bound - ε / 2))
        port) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, bound - ε < port.sum (fun φ q => q * P n φ) := by
  by_contra hnot
  push Not at hnot
  rcases hW with ⟨w₀, hw₀⟩
  let δ : R := ε / 2
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let score : ℕ → R := fun n => port.sum (fun φ q => q * P n φ)
  let T : Trader Φ R :=
    shiftTrader t (scaledTrader (fun n => ctsIndLt δ (score n) (bound - δ)) port)
  have hexp : ExploitsStream W eval P T := by
    refine exploitsStream_of_nonneg_and_inf_gain hw₀ hε ?_ ?_
    · intro n w hw
      unfold dayProfit T shiftTrader
      split_ifs with hnt
      · unfold scaledTrader
        rw [portfolioProfit_smul, portfolioProfit_eq_sub]
        have hwt_nn : 0 ≤ ctsIndLt δ (score n) (bound - δ) := ctsIndGt_nonneg _ _ _
        by_cases hpos : 0 < ctsIndLt δ (score n) (bound - δ)
        · have hlt : score n < bound - δ := lt_of_ctsIndGt_pos hδ hpos
          have hw' : bound ≤ port.sum (fun φ q => q * eval w φ) := hworld n hnt w hw
          have hdiff : 0 ≤ port.sum (fun φ q => q * eval w φ) - score n := by linarith
          exact mul_nonneg hwt_nn hdiff
        · have hzero : ctsIndLt δ (score n) (bound - δ) = 0 := le_antisymm (not_lt.mp hpos) hwt_nn
          simp [hzero]
      · simp
    · intro N
      obtain ⟨n, hn, hsc⟩ := hnot (max N t)
      have hnt : t ≤ n := le_trans (le_max_right N t) hn
      have hN : N ≤ n := le_trans (le_max_left N t) hn
      refine ⟨n, hN, ?_⟩
      unfold dayProfit T shiftTrader scaledTrader
      simp only [hnt, ↓reduceIte]
      rw [portfolioProfit_smul, portfolioProfit_eq_sub]
      have hge : score n + δ ≤ bound - δ := by dsimp [δ]; linarith
      have h1 : ctsIndLt δ (score n) (bound - δ) = 1 := ctsIndGt_eq_one_of_ge hδ hge
      rw [h1, one_mul]
      have hw' : bound ≤ port.sum (fun φ q => q * eval w₀ φ) :=
        hworld n hnt w₀ (W.limit_subset n hw₀)
      linarith
  exact hLI T hmem hexp

end ContinuousLinear

/-! ### Static-World Linear Constraints & Epistemic Corollaries -/

section LinearConstraints

variable {Φ World R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Master Linear-Constraint Upper Bound**: If every admissible world `w ∈ W` satisfies
`port.sum (fun φ q => q * eval w φ) ≤ bound` and `P` is a logical inductor against a trader class
containing the corresponding threshold short-seller, then for every `ε > 0`, eventually
`port.sum (fun φ q => q * P n φ) < bound + ε`. -/
theorem eventually_linear_le
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P)
    (port : Portfolio Φ R) (bound : R)
    (hworld : ∀ w ∈ W, port.sum (fun φ q => q * eval w φ) ≤ bound)
    {ε : R} (hε : 0 < ε)
    (hmem : thresholdTrader (fun n => bound + ε ≤ port.sum (fun φ q => q * P n φ)) (-port) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, port.sum (fun φ q => q * P n φ) < bound + ε := by
  by_contra hnot
  push Not at hnot
  have hexp : Exploits W eval P
      (thresholdTrader (fun n => bound + ε ≤ port.sum (fun φ q => q * P n φ)) (-port)) := by
    refine thresholdTrader_exploits hW hε ?_ hnot
    intro n hn w hw
    rw [portfolioProfit_neg, portfolioProfit_eq_sub, neg_sub]
    have hw' := hworld w hw
    linarith
  exact hLI _ hmem hexp

/-- **Master Linear-Constraint Lower Bound**: Dual of `eventually_linear_le`. -/
theorem eventually_linear_ge
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P)
    (port : Portfolio Φ R) (bound : R)
    (hworld : ∀ w ∈ W, bound ≤ port.sum (fun φ q => q * eval w φ))
    {ε : R} (hε : 0 < ε)
    (hmem : thresholdTrader (fun n => port.sum (fun φ q => q * P n φ) ≤ bound - ε) port ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, bound - ε < port.sum (fun φ q => q * P n φ) := by
  by_contra hnot
  push Not at hnot
  have hexp : Exploits W eval P
      (thresholdTrader (fun n => port.sum (fun φ q => q * P n φ) ≤ bound - ε) port) := by
    refine thresholdTrader_exploits hW hε ?_ hnot
    intro n hn w hw
    rw [portfolioProfit_eq_sub]
    have hw' := hworld w hw
    linarith
  exact hLI _ hmem hexp

/-- **Master Linear-Constraint Equality**: If every admissible world satisfies
`port.sum (fun φ q => q * eval w φ) = target`, then the market's portfolio price converges to
`target` within any `ε > 0`. -/
theorem eventually_linear_abs_lt
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P)
    (port : Portfolio Φ R) (target : R)
    (hworld : ∀ w ∈ W, port.sum (fun φ q => q * eval w φ) = target)
    {ε : R} (hε : 0 < ε)
    (hmemUp : thresholdTrader
      (fun n => target + ε ≤ port.sum (fun φ q => q * P n φ)) (-port) ∈ 𝒯)
    (hmemLo : thresholdTrader
      (fun n => port.sum (fun φ q => q * P n φ) ≤ target - ε) port ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, |port.sum (fun φ q => q * P n φ) - target| < ε := by
  obtain ⟨N₁, hN₁⟩ := eventually_linear_le hW hLI port target
    (fun w hw => (hworld w hw).le) hε hmemUp
  obtain ⟨N₂, hN₂⟩ := eventually_linear_ge hW hLI port target
    (fun w hw => (hworld w hw).ge) hε hmemLo
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [abs_lt]
  constructor <;> linarith

/-- Convenience predicate: `𝒯` contains all threshold traders. -/
def ContainsThresholdTraders (𝒯 : Set (Trader Φ R)) : Prop :=
  ∀ (cond : ℕ → Prop) [DecidablePred cond] (port : Portfolio Φ R),
    thresholdTrader cond port ∈ 𝒯

/-- **Boundedness**: If `lo ≤ eval w φ ≤ hi` on `W`, then eventually `lo - ε < P n φ < hi + ε`. -/
theorem eventually_bounds
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P) (hT : ContainsThresholdTraders 𝒯)
    (φ : Φ) {lo hi ε : R} (hε : 0 < ε)
    (hlo : ∀ w ∈ W, lo ≤ eval w φ) (hhi : ∀ w ∈ W, eval w φ ≤ hi) :
    ∃ N : ℕ, ∀ n ≥ N, lo - ε < P n φ ∧ P n φ < hi + ε := by
  have h1 : ∀ w ∈ W, (Finsupp.single φ (1 : R)).sum (fun ψ q => q * eval w ψ) ≤ hi := by
    intro w hw; simpa [Finsupp.sum_single_index] using hhi w hw
  have h2 : ∀ w ∈ W, lo ≤ (Finsupp.single φ (1 : R)).sum (fun ψ q => q * eval w ψ) := by
    intro w hw; simpa [Finsupp.sum_single_index] using hlo w hw
  obtain ⟨N₁, hN₁⟩ := eventually_linear_le hW hLI (Finsupp.single φ 1) hi h1 hε (hT _ _)
  obtain ⟨N₂, hN₂⟩ := eventually_linear_ge hW hLI (Finsupp.single φ 1) lo h2 hε (hT _ _)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hu := hN₁ n (le_trans (le_max_left _ _) hn)
  have hl := hN₂ n (le_trans (le_max_right _ _) hn)
  simp only [Finsupp.sum_single_index, zero_mul, one_mul] at hu hl
  exact ⟨hl, hu⟩

/-- **Provability Induction (Theorem Convergence)**: If `eval w φ = 1` on all admissible worlds,
then `P n φ` converges to `1`. -/
theorem provability_induction
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P) (hT : ContainsThresholdTraders 𝒯)
    (φ : Φ) (hvalid : ∀ w ∈ W, eval w φ = 1) {ε : R} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |P n φ - 1| < ε := by
  have hw : ∀ w ∈ W, (Finsupp.single φ (1 : R)).sum (fun ψ q => q * eval w ψ) = 1 := by
    intro w hw; simpa [Finsupp.sum_single_index] using hvalid w hw
  obtain ⟨N, hN⟩ := eventually_linear_abs_lt hW hLI (Finsupp.single φ 1) 1 hw hε (hT _ _) (hT _ _)
  refine ⟨N, fun n hn => ?_⟩
  simpa [Finsupp.sum_single_index] using hN n hn

/-- **Disproof Convergence**: If `eval w φ = 0` on all admissible worlds, then `P n φ` converges
to `0`. -/
theorem disproof_convergence
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P) (hT : ContainsThresholdTraders 𝒯)
    (φ : Φ) (href : ∀ w ∈ W, eval w φ = 0) {ε : R} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |P n φ| < ε := by
  have hw : ∀ w ∈ W, (Finsupp.single φ (1 : R)).sum (fun ψ q => q * eval w ψ) = 0 := by
    intro w hw; simpa [Finsupp.sum_single_index] using href w hw
  obtain ⟨N, hN⟩ := eventually_linear_abs_lt hW hLI (Finsupp.single φ 1) 0 hw hε (hT _ _) (hT _ _)
  refine ⟨N, fun n hn => ?_⟩
  simpa [Finsupp.sum_single_index] using hN n hn

/-- **Monotonicity / Implication Coherence**: If `eval w φ ≤ eval w ψ` on all admissible worlds,
then eventually `P n φ < P n ψ + ε`. -/
theorem coherence_implication
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P) (hT : ContainsThresholdTraders 𝒯)
    (φ ψ : Φ) (himp : ∀ w ∈ W, eval w φ ≤ eval w ψ) {ε : R} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, P n φ < P n ψ + ε := by
  let port : Portfolio Φ R := Finsupp.single φ 1 + Finsupp.single ψ (-1)
  have hsum_eval : ∀ f : Φ → R, port.sum (fun χ q => q * f χ) = f φ - f ψ := by
    intro f
    simp only [port]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
    ring
  have hw : ∀ w ∈ W, port.sum (fun χ q => q * eval w χ) ≤ 0 := by
    intro w hw
    rw [hsum_eval]
    linarith [himp w hw]
  obtain ⟨N, hN⟩ := eventually_linear_le hW hLI port 0 hw hε (hT _ _)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [hsum_eval] at h
  linarith

/-- **Negation Coherence**: If `eval w φ + eval w ψ = 1` on all admissible worlds, then
`P n φ + P n ψ` converges to `1`. -/
theorem coherence_negation
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P) (hT : ContainsThresholdTraders 𝒯)
    (φ ψ : Φ) (hneg : ∀ w ∈ W, eval w φ + eval w ψ = 1) {ε : R} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |P n φ + P n ψ - 1| < ε := by
  let port : Portfolio Φ R := Finsupp.single φ 1 + Finsupp.single ψ 1
  have hsum : ∀ f : Φ → R, port.sum (fun χ q => q * f χ) = f φ + f ψ := by
    intro f
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    simp [Finsupp.sum_single_index]
  have hw : ∀ w ∈ W, port.sum (fun χ q => q * eval w χ) = 1 := by
    intro w hw
    rw [hsum]
    exact hneg w hw
  obtain ⟨N, hN⟩ := eventually_linear_abs_lt hW hLI port 1 hw hε (hT _ _) (hT _ _)
  refine ⟨N, fun n hn => ?_⟩
  simpa [hsum] using hN n hn

/-- **Affine Expectation Linearity**: If `eval w Z = a * eval w X + b * eval w Y + d` on all
admissible worlds, then `P n Z` converges to `a * P n X + b * P n Y + d`. -/
theorem coherence_affine_expectation
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P) (hT : ContainsThresholdTraders 𝒯)
    (X Y Z : Φ) (a b d : R)
    (haff : ∀ w ∈ W, eval w Z = a * eval w X + b * eval w Y + d) {ε : R} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |P n Z - (a * P n X + b * P n Y + d)| < ε := by
  let port : Portfolio Φ R :=
    Finsupp.single Z 1 + (Finsupp.single X (-a) + Finsupp.single Y (-b))
  have hsum : ∀ f : Φ → R, port.sum (fun χ q => q * f χ) = f Z - a * f X - b * f Y := by
    intro f
    simp only [port]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
      Finsupp.sum_single_index (zero_mul _)]
    ring
  have hw : ∀ w ∈ W, port.sum (fun χ q => q * eval w χ) = d := by
    intro w hw
    rw [hsum, haff w hw]
    ring
  obtain ⟨N, hN⟩ := eventually_linear_abs_lt hW hLI port d hw hε (hT _ _) (hT _ _)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [hsum] at h
  have heq : P n Z - a * P n X - b * P n Y - d = P n Z - (a * P n X + b * P n Y + d) := by ring
  rwa [← heq]

/-- **Inclusion–Exclusion / Finite Additivity Coherence**: If
`eval w φOr + eval w φAnd = eval w φ + eval w ψ` on all admissible worlds, then
`P n φOr + P n φAnd - P n φ - P n ψ` converges to `0`. -/
theorem coherence_inclusion_exclusion
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P) (hT : ContainsThresholdTraders 𝒯)
    (φ ψ φOr φAnd : Φ)
    (hie : ∀ w ∈ W, eval w φOr + eval w φAnd = eval w φ + eval w ψ) {ε : R} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |P n φOr + P n φAnd - P n φ - P n ψ| < ε := by
  let port : Portfolio Φ R :=
    (Finsupp.single φOr 1 + Finsupp.single φAnd 1) +
      (Finsupp.single φ (-1) + Finsupp.single ψ (-1))
  have hsum : ∀ f : Φ → R, port.sum (fun χ q => q * f χ) = f φOr + f φAnd - f φ - f ψ := by
    intro f
    simp only [port]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
    ring
  have hw : ∀ w ∈ W, port.sum (fun χ q => q * eval w χ) = 0 := by
    intro w hw
    rw [hsum]
    linarith [hie w hw]
  obtain ⟨N, hN⟩ := eventually_linear_abs_lt hW hLI port 0 hw hε (hT _ _) (hT _ _)
  refine ⟨N, fun n hn => ?_⟩
  simpa [hsum] using hN n hn

end LinearConstraints

/-! ### Buy-Low / Sell-High Oscillation Trader & Cauchy Convergence of Beliefs -/

section Convergence

variable {Φ World R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Holding state of the buy-low/sell-high oscillation trader at the *start* of day `n`:
`false` = flat, `true` = holding `+1` share of `φ`. -/
def oscHolding (P : Market Φ R) (φ : Φ) (a b : R) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    if oscHolding P φ a b n then !(decide (b ≤ P n φ)) else decide (P n φ ≤ a)

/-- Number of completed buy-low/sell-high round-trips through day `N` (inclusive). -/
def oscTrips (P : Market Φ R) (φ : Φ) (a b : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    oscTrips P φ a b n +
      if oscHolding P φ a b (n + 1) && decide (b ≤ P (n + 1) φ) then 1 else 0

/-- Buy-low / sell-high trader: buys `+1` share when flat and `P n φ ≤ a`, sells `-1` share
when holding and `b ≤ P n φ`. -/
noncomputable def oscillationTrader (P : Market Φ R) (φ : Φ) (a b : R) : Trader Φ R :=
  fun n =>
    if oscHolding P φ a b n then
      if b ≤ P n φ then Finsupp.single φ (-1) else 0
    else
      if P n φ ≤ a then Finsupp.single φ 1 else 0

/-- **Round-Trip Accounting Invariant**: Through day `N`, cumulative profit is at least
`oscTrips * (b - a)` plus `(eval w φ - a)` if currently holding an open share. -/
theorem osc_profit_invariant (P : Market Φ R) (eval : World → Φ → R)
    (φ : Φ) (a b : R) (w : World) (N : ℕ) :
    (oscTrips P φ a b N : R) * (b - a) +
        (if oscHolding P φ a b (N + 1) then eval w φ - a else 0) ≤
      worldProfit P eval (oscillationTrader P φ a b) w N := by
  induction N with
  | zero =>
    rw [worldProfit_zero]
    simp only [oscTrips, oscHolding, dayProfit, oscillationTrader, Nat.cast_zero, zero_mul,
      zero_add, Bool.false_eq_true, ↓reduceIte]
    by_cases h : P 0 φ ≤ a
    · simp only [h, decide_true, ↓reduceIte, portfolioProfit_single, one_mul]
      linarith
    · simp [h]
  | succ N ih =>
    rw [worldProfit_succ]
    have htrips_succ : (oscTrips P φ a b (N + 1) : R) =
        (oscTrips P φ a b N : R) +
          if oscHolding P φ a b (N + 1) && decide (b ≤ P (N + 1) φ) then 1 else 0 := by
      simp [oscTrips]
    have hhold_next : oscHolding P φ a b (N + 2) =
        if oscHolding P φ a b (N + 1) then !(decide (b ≤ P (N + 1) φ))
        else decide (P (N + 1) φ ≤ a) := rfl
    have hstep :
        (if oscHolding P φ a b (N + 1) && decide (b ≤ P (N + 1) φ) then (1 : R) else 0) * (b - a) +
          (if oscHolding P φ a b (N + 2) then eval w φ - a else 0) -
          (if oscHolding P φ a b (N + 1) then eval w φ - a else 0) ≤
        dayProfit P eval (oscillationTrader P φ a b) w (N + 1) := by
      rw [hhold_next]
      unfold dayProfit oscillationTrader
      cases hhold : oscHolding P φ a b (N + 1)
      · by_cases hbuy : P (N + 1) φ ≤ a
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul, hbuy, decide_true,
            zero_add, sub_zero, portfolioProfit_single, one_mul]
          linarith
        · simp [hbuy]
      · by_cases hsell : b ≤ P (N + 1) φ
        · simp only [Bool.true_and, hsell, decide_true, ↓reduceIte, one_mul, Bool.not_true,
            Bool.false_eq_true, add_zero, portfolioProfit_single, neg_one_mul]
          linarith
        · simp [hsell]
    have h12 : N + 1 + 1 = N + 2 := rfl
    rw [h12, htrips_succ]
    linarith

omit [CommRing R] [IsStrictOrderedRing R] in
/-- If `P n φ ≤ a` infinitely often and `b ≤ P n φ` infinitely often, `oscTrips` is unbounded. -/
theorem oscTrips_unbounded (P : Market Φ R) (φ : Φ) (a b : R)
    (hlow : ∀ N, ∃ n ≥ N, P n φ ≤ a) (hhigh : ∀ N, ∃ n ≥ N, b ≤ P n φ) :
    ∀ k : ℕ, ∃ N : ℕ, k ≤ oscTrips P φ a b N := by
  have hmono : ∀ m n, m ≤ n → oscTrips P φ a b m ≤ oscTrips P φ a b n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step n _ ih =>
      exact le_trans ih (Nat.le_add_right _ _)
  have hstep_trip : ∀ N : ℕ, ∃ M ≥ N, oscTrips P φ a b N + 1 ≤ oscTrips P φ a b M := by
    intro N
    have hreach_hold : ∃ n₁ ≥ N + 1, oscHolding P φ a b n₁ = true := by
      by_cases h0 : oscHolding P φ a b (N + 1) = true
      · exact ⟨N + 1, le_rfl, h0⟩
      · obtain ⟨m, hm, hpm⟩ := hlow (N + 1)
        by_cases hm_hold : oscHolding P φ a b m = true
        · exact ⟨m, hm, hm_hold⟩
        · refine ⟨m + 1, Nat.le_trans hm (Nat.le_succ m), ?_⟩
          simp [oscHolding, hm_hold, hpm]
    obtain ⟨n₁, hn₁, hhold₁⟩ := hreach_hold
    obtain ⟨m₂, hm₂, hpm₂⟩ := hhigh n₁
    have hex : ∃ d : ℕ, b ≤ P (n₁ + d) φ := ⟨m₂ - n₁, by rwa [Nat.add_sub_of_le hm₂]⟩
    classical
    let d := Nat.find hex
    have hd_spec : b ≤ P (n₁ + d) φ := Nat.find_spec hex
    have hd_min : ∀ j < d, ¬ b ≤ P (n₁ + j) φ := fun j hj => Nat.find_min hex hj
    have hstill_hold : ∀ j ≤ d, oscHolding P φ a b (n₁ + j) = true := by
      intro j hj
      induction j with
      | zero => simpa using hhold₁
      | succ j ih =>
        have hprev := ih (Nat.le_of_succ_le hj)
        have hnsell : ¬ b ≤ P (n₁ + j) φ := hd_min j (Nat.lt_of_succ_le hj)
        change oscHolding P φ a b (n₁ + j + 1) = true
        simp [oscHolding, hprev, hnsell]
    have hhold_at_sell : oscHolding P φ a b (n₁ + d) = true := hstill_hold d le_rfl
    have hpos : n₁ + d ≥ 1 := by omega
    obtain ⟨M, hM⟩ : ∃ M, n₁ + d = M + 1 := ⟨n₁ + d - 1, by omega⟩
    refine ⟨M + 1, by omega, ?_⟩
    have htrip_eq : oscTrips P φ a b (M + 1) = oscTrips P φ a b M + 1 := by
      rw [oscTrips, ← hM, hhold_at_sell]
      simp [hd_spec]
    have hNM : N ≤ M := by omega
    rw [htrip_eq]
    exact Nat.add_le_add_right (hmono N M hNM) 1
  intro k
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    rcases ih with ⟨N, hN⟩
    rcases hstep_trip N with ⟨M, _, hM⟩
    exact ⟨M, le_trans (Nat.add_le_add_right hN 1) hM⟩

/-- **No-Oscillation Theorem**: If `eval w φ` is uniformly bounded below on nonempty `W`, and
`P` is a logical inductor against a trader class containing `oscillationTrader P φ a b` (for
`a < b`), then `P n φ` cannot cross `≤ a` and `≥ b` infinitely often. -/
theorem no_oscillation [Archimedean R]
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P)
    (φ : Φ) {lo a b : R} (hab : a < b)
    (hlo : ∀ w ∈ W, lo ≤ eval w φ)
    (hmem : oscillationTrader P φ a b ∈ 𝒯) :
    ¬ ((∀ N, ∃ n ≥ N, P n φ ≤ a) ∧ (∀ N, ∃ n ≥ N, b ≤ P n φ)) := by
  rintro ⟨hlow, hhigh⟩
  apply hLI _ hmem
  constructor
  · refine ⟨max 0 (a - lo), fun w hw N => ?_⟩
    have hinv := osc_profit_invariant P eval φ a b w N
    have htrips_nonneg : 0 ≤ (oscTrips P φ a b N : R) * (b - a) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hab).le
    have hrem : -max 0 (a - lo) ≤ if oscHolding P φ a b (N + 1) then eval w φ - a else 0 := by
      split_ifs
      · have h1 : a - lo ≤ max 0 (a - lo) := le_max_right _ _
        linarith [hlo w hw]
      · have h0 : (0 : R) ≤ max 0 (a - lo) := le_max_left _ _
        linarith
    linarith
  · rcases hW with ⟨w, hw⟩
    refine ⟨w, hw, fun M => ?_⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    let C : R := max 0 (a - lo)
    obtain ⟨k, hk⟩ := Archimedean.arch (M + C) hba
    obtain ⟨N, hN⟩ := oscTrips_unbounded P φ a b hlow hhigh (k + 1)
    refine ⟨N, ?_⟩
    have hinv := osc_profit_invariant P eval φ a b w N
    have hrem : -C ≤ if oscHolding P φ a b (N + 1) then eval w φ - a else 0 := by
      split_ifs
      · have h1 : a - lo ≤ C := le_max_right _ _
        linarith [hlo w hw]
      · have h0 : (0 : R) ≤ C := le_max_left _ _
        linarith
    have hk' : M + C ≤ (k : R) * (b - a) := by simpa [nsmul_eq_mul] using hk
    have h1 : M + C < ((k + 1 : ℕ) : R) * (b - a) := by
      calc
        M + C ≤ (k : R) * (b - a) := hk'
        _ < (k : R) * (b - a) + (b - a) := lt_add_of_pos_right _ hba
        _ = ((k + 1 : ℕ) : R) * (b - a) := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : R) * (b - a) ≤ (oscTrips P φ a b N : R) * (b - a) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hba.le
    linarith

end Convergence

section CauchyBeliefs

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Cauchy Convergence of Logical Inductor Beliefs (over any Archimedean ordered field,
e.g. `ℚ`)**: For any bounded claim `φ` (`lo ≤ eval w φ ≤ hi` on nonempty `W`), if `P` is a
logical inductor against threshold traders and buy-low/sell-high oscillation traders, then the
price sequence `n ↦ P n φ` is Cauchy (`∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |P m φ - P n φ| < ε`). -/
theorem belief_cauchy
    {W : Set World} (hW : W.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor W eval 𝒯 P)
    (hThresh : ContainsThresholdTraders 𝒯)
    (φ : Φ)
    (hOsc : ∀ a b : R, a < b → oscillationTrader P φ a b ∈ 𝒯)
    {lo hi : R}
    (hlo : ∀ w ∈ W, lo ≤ eval w φ) (hhi : ∀ w ∈ W, eval w φ ≤ hi)
    {ε : R} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |P m φ - P n φ| < ε := by
  let δ : R := ε / 4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_bounds hW hLI hThresh φ (ε := 1) zero_lt_one hlo hhi
  let L : R := lo - 1
  let U : R := hi + 1
  obtain ⟨K, hK⟩ := Archimedean.arch (U - L) hδ
  have hK' : U - L ≤ (K : R) * δ := by simpa [nsmul_eq_mul] using hK
  let inBin (j : Fin (K + 1)) (n : ℕ) : Prop :=
    L + (j.val : R) * δ ≤ P n φ ∧ P n φ ≤ L + ((j.val : R) + 1) * δ
  let infOften (j : Fin (K + 1)) : Prop := ∀ N, ∃ n ≥ N, inBin j n
  classical
  have hfin_bound : ∀ j : Fin (K + 1), ¬ infOften j → ∃ N, ∀ n ≥ N, ¬ inBin j n := by
    intro j hj
    unfold infOften at hj
    push Not at hj
    exact hj
  choose cutoff hcutoff using fun j : {j : Fin (K + 1) // ¬ infOften j} => hfin_bound j.1 j.2
  let N₁ : ℕ := max N₀ (Finset.univ.sup (fun j : {j : Fin (K + 1) // ¬ infOften j} => cutoff j))
  have hin_inf : ∀ n ≥ N₁, ∃ j : Fin (K + 1), infOften j ∧ inBin j n := by
    intro n hn
    have hbounds := hN₀ n (le_trans (le_max_left _ _) hn)
    have hge : 0 ≤ P n φ - L := by linarith [hbounds.1]
    have hle : P n φ - L ≤ (K : R) * δ := by linarith [hbounds.2]
    have hex_j : ∃ j : ℕ, (P n φ - L) / δ < (j + 1 : ℕ) := by
      obtain ⟨j, hj⟩ := exists_nat_gt ((P n φ - L) / δ)
      refine ⟨j, lt_trans hj ?_⟩
      push_cast
      linarith
    let jNat := Nat.find hex_j
    have hj_lt : (P n φ - L) / δ < (jNat + 1 : ℕ) := Nat.find_spec hex_j
    have hj_le : (jNat : R) ≤ (P n φ - L) / δ := by
      cases hj0 : jNat with
      | zero => simpa using div_nonneg hge hδ.le
      | succ k =>
        have hmin := Nat.find_min hex_j (show k < jNat by omega)
        push Not at hmin
        simpa [hj0] using hmin
    have hj_bound : jNat < K + 1 := by
      have hdiv_le : (P n φ - L) / δ ≤ (K : R) := (div_le_iff₀ hδ).mpr hle
      have hlt_cast : (jNat : R) < (K + 1 : ℕ) := by
        calc
          (jNat : R) ≤ (P n φ - L) / δ := hj_le
          _ ≤ (K : R) := hdiv_le
          _ < (K + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast hlt_cast
    let j : Fin (K + 1) := ⟨jNat, hj_bound⟩
    have hin : inBin j n := by
      constructor
      · have h1 := (le_div_iff₀ hδ).mp hj_le
        linarith
      · have h2 : (P n φ - L) / δ < (jNat : R) + 1 := by exact_mod_cast hj_lt
        have h3 := (div_lt_iff₀ hδ).mp h2
        linarith
    have hinf_j : infOften j := by
      by_contra hnot
      have hle_cut : cutoff ⟨j, hnot⟩ ≤ N₁ :=
        le_trans (Finset.le_sup (Finset.mem_univ (⟨j, hnot⟩ : {j // ¬ infOften j})))
          (le_max_right _ _)
      exact hcutoff ⟨j, hnot⟩ n (le_trans hle_cut hn) hin
    exact ⟨j, hinf_j, hin⟩
  have hclose : ∀ i j : Fin (K + 1), infOften i → infOften j → i.val + 1 < j.val → False := by
    intro i j hi hj hij
    let a := L + ((i.val : R) + 1) * δ
    let b := L + (j.val : R) * δ
    have hab : a < b := by
      have hij' : ((i.val : R) + 1) < (j.val : R) := by exact_mod_cast hij
      dsimp [a, b]
      nlinarith
    have hlow : ∀ N, ∃ n ≥ N, P n φ ≤ a := fun N =>
      let ⟨n, hn, hin⟩ := hi N
      ⟨n, hn, hin.2⟩
    have hhigh : ∀ N, ∃ n ≥ N, b ≤ P n φ := fun N =>
      let ⟨n, hn, hin⟩ := hj N
      ⟨n, hn, hin.1⟩
    exact no_oscillation hW hLI φ hab hlo (hOsc a b hab) ⟨hlow, hhigh⟩
  refine ⟨N₁, fun m hm n hn => ?_⟩
  obtain ⟨i, hi_inf, hi_in⟩ := hin_inf m hm
  obtain ⟨j, hj_inf, hj_in⟩ := hin_inf n hn
  have hij1 : ¬ (i.val + 1 < j.val) := fun h => hclose i j hi_inf hj_inf h
  have hji1 : ¬ (j.val + 1 < i.val) := fun h => hclose j i hj_inf hi_inf h
  have hdiff1 : (j.val : R) ≤ (i.val : R) + 1 := by exact_mod_cast Nat.le_of_not_lt hij1
  have hdiff2 : (i.val : R) ≤ (j.val : R) + 1 := by exact_mod_cast Nat.le_of_not_lt hji1
  rw [abs_lt]
  constructor
  · have := hi_in.1; have := hj_in.2; dsimp [δ] at *; nlinarith
  · have := hi_in.2; have := hj_in.1; dsimp [δ] at *; nlinarith

end CauchyBeliefs

end Rati.LogicalInduction
