/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Structure

/-!
# Logical Inductor Decision Theory (LI-UDT), Classic Scenarios, and the Two Major Obstacles

This module formalizes **Logical Inductor Updateless Decision Theory (LI-UDT)**, directly
mirroring `Rati/Modal/Decision.lean` for an apples-to-apples comparison between Modal Agents
and Logical Inductors, and formalizes **Demski & Garrabrant's *Two Major Obstacles for
Logical Inductor Decision Theory*** as explicit Lean barrier theorems—100% `ℝ`-free over any
Archimedean ordered field `R` (such as `ℚ`):

## Main Results

1. **§1–§2 Abstract LI-UDT & Exploration-Funded Counterfactual Accuracy**:
   * `condUtil`: Counterfactual conditional expected utility `P n (joint n a) / P n (act n a)`.
   * `li_udt_joint_upper` & `li_udt_joint_lower`: Proved in a few lines via
     `Structure.seqArb_eventually_false`—eventually
     `|P n (joint n a) - payoff a * P n (act n a)| < ε`.
   * `li_udt_condUtil_accurate`: Under an exploration floor `η ≤ P n (act n a)`, counterfactual
     expected utilities converge to the true `payoff a`.
   * `li_udt_selects_optimal`: For any finite-action decision problem with unique optimal action
     `a*`, exploring LI-UDT eventually strictly prefers `a*` over every `b ≠ a*`.
2. **§3 Classic Decision Scenarios (Direct Mirror of `Rati/Modal/Decision.lean`)**:
   * `li_five_ten_takes_ten`: Exploring LI-UDT takes `$10` (avoiding spurious proofs).
   * `li_newcomb_one_boxes`: Exploring LI-UDT one-boxes on Newcomb's problem.
   * `li_transparent_newcomb_one_boxes`: Policy-level LI-UDT one-boxes on Transparent Newcomb.
   * `li_hitchhiker_pays`: Exploring LI-UDT pays on Parfit's Hitchhiker.
3. **§4 Demski & Garrabrant's Two Major Obstacles (Exact Barrier Theorems)**:
   * **Obstacle 1A (`obstacle1_greedy_spurious_trap`)**: Without exploration, a deterministic
     greedy LI-UDT agent on 5-and-10 is permanently trapped taking `$5` under a market unexploitable
     against `Set.univ`.
   * **Obstacle 1B (`obstacle1_summable_exploration_blindness`)**: Even with strictly positive
     summable exploration `p_n = (1 / 2) ^ (n + 1)`, a market can assign `condUtil = 0` to the
     `$10` action *forever* (100% wrong!) while remaining unexploitable against every
     bounded-share trader.
   * **Obstacle 2 (`obstacle2_one_shot_blindness`)**: Overwriting any Logical Inductor on any
     finite decision horizon `n < N₀` with completely inverted counterfactual valuations still
     yields a valid Logical Inductor (corollary of `isLogicalInductorStream_of_eventually_eq`),
     proving the Logical Induction Criterion places zero constraints on one-shot / finite-horizon
     decisions without an additional stationarity link.
-/

namespace Rati.LogicalInduction.Decision

open Rati.LogicalInduction

/-! ### §1 Abstract LI-UDT Setup & Counterfactual Arbitrage Legs -/

section LIUDT

variable {A Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A repeated / sequential decision environment over finite action space `A`, claim space `Φ`,
and `[0, 1]`-valued utilities:
* `actClaim n a`: Boolean claim "agent takes action `a` on day `n`".
* `utilClaim n`: `[0, 1]`-valued utility claim `U_n`.
* `jointClaim n a`: joint claim `U_n · 1_{act n = a}`. -/
structure DecisionEnv (A Φ : Type*) where
  /-- Claim asserting that action `a` is taken on day `n`. -/
  actClaim : ℕ → A → Φ
  /-- Utility claim on day `n`. -/
  utilClaim : ℕ → Φ
  /-- Joint claim `utilClaim n * actClaim n a`. -/
  jointClaim : ℕ → A → Φ

/-- Counterfactual conditional expected utility `E_n[U_n | A_n = a] = P n (U_n · 1_a) / P n (1_a)`
with configurable fallback value `fallback` when `P n (1_a) = 0`. -/
def condUtil (env : DecisionEnv A Φ) (P : Market Φ R) (fallback : R) (n : ℕ) (a : A) : R :=
  if P n (env.actClaim n a) = 0 then fallback
  else P n (env.jointClaim n a) / P n (env.actClaim n a)

/-- One-day counterfactual upper arbitrage leg for action `a`: on day `k`, sells `-1` share of
`jointClaim k a` and buys `+payoff` shares of `actClaim k a`.
Once `utilClaim k = payoff` on `actClaim k a = 1`, all `eval w` terms cancel identically in both
`actClaim k a = 0` and `actClaim k a = 1` worlds, leaving
`P k (jointClaim k a) - payoff * P k (actClaim k a)`! -/
noncomputable def jointUpperLeg (env : DecisionEnv A Φ) (a : A) (payoff : R) (k : ℕ) :
    Trader Φ R :=
  fun n =>
    if n = k then
      Finsupp.single (env.jointClaim k a) (-1) + Finsupp.single (env.actClaim k a) payoff
    else 0

/-- One-day counterfactual lower arbitrage leg for action `a`: negates `jointUpperLeg` (buys `+1`
of `jointClaim k a`, sells `-payoff` of `actClaim k a`). -/
noncomputable def jointLowerLeg (env : DecisionEnv A Φ) (a : A) (payoff : R) (k : ℕ) :
    Trader Φ R :=
  fun n =>
    if n = k then
      Finsupp.single (env.jointClaim k a) 1 + Finsupp.single (env.actClaim k a) (-payoff)
    else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem worldProfit_jointUpperLeg (env : DecisionEnv A Φ) (P : Market Φ R)
    (eval : World → Φ → R) (a : A) (payoff : R) (w : World) {k N : ℕ} (hkN : k ≤ N) :
    worldProfit P eval (jointUpperLeg env a payoff k) w N =
      (P k (env.jointClaim k a) - eval w (env.jointClaim k a)) +
        payoff * (eval w (env.actClaim k a) - P k (env.actClaim k a)) := by
  unfold worldProfit
  have hsplit : ∀ n ∈ Finset.range (N + 1),
      dayProfit P eval (jointUpperLeg env a payoff k) w n =
        if n = k then
          (P k (env.jointClaim k a) - eval w (env.jointClaim k a)) +
            payoff * (eval w (env.actClaim k a) - P k (env.actClaim k a))
        else 0 := by
    intro n _
    unfold dayProfit jointUpperLeg
    split_ifs with h
    · subst h
      rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single]
      ring
    · simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
  have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)
  simp [hk_mem]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem worldProfit_jointLowerLeg (env : DecisionEnv A Φ) (P : Market Φ R)
    (eval : World → Φ → R) (a : A) (payoff : R) (w : World) {k N : ℕ} (hkN : k ≤ N) :
    worldProfit P eval (jointLowerLeg env a payoff k) w N =
      (eval w (env.jointClaim k a) - P k (env.jointClaim k a)) +
        payoff * (P k (env.actClaim k a) - eval w (env.actClaim k a)) := by
  unfold worldProfit
  have hsplit : ∀ n ∈ Finset.range (N + 1),
      dayProfit P eval (jointLowerLeg env a payoff k) w n =
        if n = k then
          (eval w (env.jointClaim k a) - P k (env.jointClaim k a)) +
            payoff * (P k (env.actClaim k a) - eval w (env.actClaim k a))
        else 0 := by
    intro n _
    unfold dayProfit jointLowerLeg
    split_ifs with h
    · subst h
      rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single]
      ring
    · simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
  have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)
  simp [hk_mem]

/-- **Counterfactual Joint Price Accuracy (Upper Half)**:
If on `W.atDay (reveal k)`, `eval w (jointClaim k a) = payoff * eval w (actClaim k a)` (which
holds whenever `actClaim k a ∈ {0, 1}` and taking `a` yields utility `payoff`), then eventually
`P n (jointClaim n a) - payoff * P n (actClaim n a) < ε`. -/
theorem li_udt_joint_upper [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (env : DecisionEnv A Φ) (a : A) (payoff : R) (reveal : ℕ → ℕ)
    (hpay0 : 0 ≤ payoff) (hpay1 : payoff ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k),
      eval w (env.jointClaim k a) = payoff * eval w (env.actClaim k a))
    {ε : R} (hε : 0 < ε)
    (hmem : seqArbTrader
      (fun k => ε ≤ P k (env.jointClaim k a) - payoff * P k (env.actClaim k a))
      id reveal (jointUpperLeg env a payoff) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n (env.jointClaim n a) - payoff * P n (env.actClaim n a) < ε := by
  have hnot := seqArb_eventually_false hW hLI
    (fun k => ε ≤ P k (env.jointClaim k a) - payoff * P k (env.actClaim k a))
    id reveal (fun _ => le_rfl)
    (jointUpperLeg env a payoff)
    (fun k n hnk => by simp [jointUpperLeg, Nat.ne_of_lt hnk])
    (B := 2) (by norm_num) hε
    (fun k N hkN w hw => by
      rw [worldProfit_jointUpperLeg env P eval a payoff w hkN]
      have h1 : -1 ≤ P k (env.jointClaim k a) - eval w (env.jointClaim k a) := by
        linarith [(hP k (env.jointClaim k a)).1, (hbounds N w hw (env.jointClaim k a)).2]
      have h2 : -1 ≤ payoff * (eval w (env.actClaim k a) - P k (env.actClaim k a)) := by
        have hd : -1 ≤ eval w (env.actClaim k a) - P k (env.actClaim k a) := by
          linarith [(hbounds N w hw (env.actClaim k a)).1, (hP k (env.actClaim k a)).2]
        have := mul_le_mul_of_nonneg_left hd hpay0
        linarith
      linarith)
    (fun k N hkN hrevN hop w hw => by
      rw [worldProfit_jointUpperLeg env P eval a payoff w (show k ≤ N from hkN),
        hsettle k w (W.anti hrevN hw)]
      linarith)
    hmem
  rcases hnot with ⟨N, hN⟩
  exact ⟨N, fun n hn => lt_of_not_ge (hN n hn)⟩

/-- **Counterfactual Joint Price Accuracy (Lower Half)**:
Dual of `li_udt_joint_upper`: eventually
`payoff * P n (actClaim n a) - P n (jointClaim n a) < ε`. -/
theorem li_udt_joint_lower [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (env : DecisionEnv A Φ) (a : A) (payoff : R) (reveal : ℕ → ℕ)
    (hpay0 : 0 ≤ payoff) (hpay1 : payoff ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k),
      eval w (env.jointClaim k a) = payoff * eval w (env.actClaim k a))
    {ε : R} (hε : 0 < ε)
    (hmem : seqArbTrader
      (fun k => ε ≤ payoff * P k (env.actClaim k a) - P k (env.jointClaim k a))
      id reveal (jointLowerLeg env a payoff) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, payoff * P n (env.actClaim n a) - P n (env.jointClaim n a) < ε := by
  have hnot := seqArb_eventually_false hW hLI
    (fun k => ε ≤ payoff * P k (env.actClaim k a) - P k (env.jointClaim k a))
    id reveal (fun _ => le_rfl)
    (jointLowerLeg env a payoff)
    (fun k n hnk => by simp [jointLowerLeg, Nat.ne_of_lt hnk])
    (B := 2) (by norm_num) hε
    (fun k N hkN w hw => by
      rw [worldProfit_jointLowerLeg env P eval a payoff w hkN]
      have h1 : -1 ≤ eval w (env.jointClaim k a) - P k (env.jointClaim k a) := by
        linarith [(hbounds N w hw (env.jointClaim k a)).1, (hP k (env.jointClaim k a)).2]
      have h2 : -1 ≤ payoff * (P k (env.actClaim k a) - eval w (env.actClaim k a)) := by
        have hd : -1 ≤ P k (env.actClaim k a) - eval w (env.actClaim k a) := by
          linarith [(hP k (env.actClaim k a)).1, (hbounds N w hw (env.actClaim k a)).2]
        have := mul_le_mul_of_nonneg_left hd hpay0
        linarith
      linarith)
    (fun k N hkN hrevN hop w hw => by
      rw [worldProfit_jointLowerLeg env P eval a payoff w (show k ≤ N from hkN),
        hsettle k w (W.anti hrevN hw)]
      linarith)
    hmem
  rcases hnot with ⟨N, hN⟩
  exact ⟨N, fun n hn => lt_of_not_ge (hN n hn)⟩

/-- **Exploration-Funded Counterfactual Accuracy**:
If action `a` maintains a positive exploration floor `η ≤ P n (actClaim n a)` (`η > 0`), then
for every `δ > 0`, eventually `|condUtil env P fallback n a - payoff| < δ`! -/
theorem li_udt_condUtil_accurate [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (env : DecisionEnv A Φ) (a : A) (payoff fallback η δ : R) (reveal : ℕ → ℕ)
    (hpay0 : 0 ≤ payoff) (hpay1 : payoff ≤ 1) (hη : 0 < η) (hδ : 0 < δ)
    (hexplore : ∀ n, η ≤ P n (env.actClaim n a))
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k),
      eval w (env.jointClaim k a) = payoff * eval w (env.actClaim k a))
    (hmem_hi : seqArbTrader
      (fun k => δ * η ≤ P k (env.jointClaim k a) - payoff * P k (env.actClaim k a))
      id reveal (jointUpperLeg env a payoff) ∈ 𝒯)
    (hmem_lo : seqArbTrader
      (fun k => δ * η ≤ payoff * P k (env.actClaim k a) - P k (env.jointClaim k a))
      id reveal (jointLowerLeg env a payoff) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, |condUtil env P fallback n a - payoff| < δ := by
  have hε : 0 < δ * η := mul_pos hδ hη
  obtain ⟨N₁, hN₁⟩ := li_udt_joint_upper hW hLI env a payoff reveal hpay0 hpay1
    hbounds hP hsettle hε hmem_hi
  obtain ⟨N₂, hN₂⟩ := li_udt_joint_lower hW hLI env a payoff reveal hpay0 hpay1
    hbounds hP hsettle hε hmem_lo
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hp_pos : 0 < P n (env.actClaim n a) := lt_of_lt_of_le hη (hexplore n)
  have hcond : condUtil env P fallback n a =
      P n (env.jointClaim n a) / P n (env.actClaim n a) := by
    unfold condUtil
    exact ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hp_pos))
  rw [hcond, abs_lt]
  have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  have hδη : δ * η ≤ δ * P n (env.actClaim n a) := mul_le_mul_of_nonneg_left (hexplore n) hδ.le
  constructor
  · have hlt : (payoff - δ) * P n (env.actClaim n a) < P n (env.jointClaim n a) := by linarith
    have := (lt_div_iff₀ hp_pos).mpr hlt
    linarith
  · have hlt : P n (env.jointClaim n a) < (payoff + δ) * P n (env.actClaim n a) := by linarith
    have := (div_lt_iff₀ hp_pos).mpr hlt
    linarith

/-- **General Optimal-Action Theorem for Exploring LI-UDT**:
In any finite-action decision problem (`[Finite A]`) with true counterfactual payoff function
`payoff : A → R` and a unique strictly optimal action `a*`, if every action maintains exploration
floor `η > 0`, then eventually
`∀ b ≠ a*, condUtil env P fallback n b < condUtil env P fallback n a*`
— so an exploring LI-UDT agent strictly selects `a*` on every non-exploration day! -/
theorem li_udt_selects_optimal [Finite A] [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (env : DecisionEnv A Φ) (payoff : A → R) (aStar : A) (fallback η : R)
    (reveal : A → ℕ → ℕ)
    (hpay : ∀ a, 0 ≤ payoff a ∧ payoff a ≤ 1) (hη : 0 < η)
    (hopt : ∀ b, b ≠ aStar → payoff b < payoff aStar)
    (hexplore : ∀ a n, η ≤ P n (env.actClaim n a))
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ a k, ∀ w ∈ W.atDay (reveal a k),
      eval w (env.jointClaim k a) = payoff a * eval w (env.actClaim k a))
    (hmem_hi : ∀ a δ, 0 < δ → seqArbTrader
      (fun k => δ * η ≤ P k (env.jointClaim k a) - payoff a * P k (env.actClaim k a))
      id (reveal a) (jointUpperLeg env a (payoff a)) ∈ 𝒯)
    (hmem_lo : ∀ a δ, 0 < δ → seqArbTrader
      (fun k => δ * η ≤ payoff a * P k (env.actClaim k a) - P k (env.jointClaim k a))
      id (reveal a) (jointLowerLeg env a (payoff a)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b, b ≠ aStar →
      condUtil env P fallback n b < condUtil env P fallback n aStar := by
  classical
  have : Fintype A := Fintype.ofFinite A
  -- For each `b ≠ aStar`, pick tolerance `δ_b = (payoff aStar - payoff b) / 2 > 0`
  have hpair : ∀ b : A, b ≠ aStar →
      ∃ N_b : ℕ, ∀ n ≥ N_b, condUtil env P fallback n b < condUtil env P fallback n aStar := by
    intro b hne
    let δ : R := (payoff aStar - payoff b) / 2
    have hδ : 0 < δ := div_pos (sub_pos.mpr (hopt b hne)) (by norm_num)
    obtain ⟨N₁, hN₁⟩ := li_udt_condUtil_accurate hW hLI env aStar (payoff aStar) fallback η δ
      (reveal aStar) (hpay aStar).1 (hpay aStar).2 hη hδ (hexplore aStar) hbounds hP
      (hsettle aStar) (hmem_hi aStar δ hδ) (hmem_lo aStar δ hδ)
    obtain ⟨N₂, hN₂⟩ := li_udt_condUtil_accurate hW hLI env b (payoff b) fallback η δ
      (reveal b) (hpay b).1 (hpay b).2 hη hδ (hexplore b) hbounds hP
      (hsettle b) (hmem_hi b δ hδ) (hmem_lo b δ hδ)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := (abs_lt.mp (hN₁ n (le_trans (le_max_left N₁ N₂) hn))).1
    have h2 := (abs_lt.mp (hN₂ n (le_trans (le_max_right N₁ N₂) hn))).2
    dsimp [δ] at h1 h2
    linarith
  -- Uniformly combine over the finite set `Finset.univ : Finset A`
  have hall : ∀ s : Finset A,
      ∃ N : ℕ, ∀ n ≥ N, ∀ b ∈ s, b ≠ aStar →
        condUtil env P fallback n b < condUtil env P fallback n aStar := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
    | insert b s hb ih =>
      obtain ⟨Ns, hNs⟩ := ih
      by_cases hba : b = aStar
      · refine ⟨Ns, fun n hn x hx hne => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact absurd hba hne
        · exact hNs n hn x hxs hne
      · obtain ⟨Nb, hNb⟩ := hpair b hba
        refine ⟨max Nb Ns, fun n hn x hx hne => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hNb n (le_trans (le_max_left Nb Ns) hn)
        · exact hNs n (le_trans (le_max_right Nb Ns) hn) x hxs hne
  obtain ⟨N, hN⟩ := hall Finset.univ
  exact ⟨N, fun n hn b hne => hN n hn b (Finset.mem_univ b) hne⟩

end LIUDT

/-! ### §3 Classic Scenarios (Direct Mirror of `Rati/Modal/Decision.lean`) -/

section ClassicScenarios

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- Actions in the 5-and-10 problem (mirroring `Rati.Modal.Decision.Action510`). -/
inductive Action510
  | take5
  | take10
deriving DecidableEq, Repr

instance : Fintype Action510 where
  elems := {.take5, .take10}
  complete a := by cases a <;> simp

/-- Normalized payoffs for 5-and-10: `$5 ↦ 1/2`, `$10 ↦ 1`. -/
def payoff510 : Action510 → R
  | .take5 => 1 / 2
  | .take10 => 1

/-- **LI-UDT Solves 5-and-10 (No Spurious Proofs)**:
Under exploration floor `η > 0`, LI-UDT eventually strictly prefers `.take10` over `.take5`
(contrasting with `Rati.Modal.Decision.spurious_proof_takes_five`). -/
theorem li_five_ten_takes_ten
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (env : DecisionEnv Action510 Φ) (fallback η : R) (reveal : Action510 → ℕ → ℕ)
    (hη : 0 < η) (hexplore : ∀ a n, η ≤ P n (env.actClaim n a))
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ a k, ∀ w ∈ W.atDay (reveal a k),
      eval w (env.jointClaim k a) = payoff510 a * eval w (env.actClaim k a))
    (hmem_hi : ∀ a δ, 0 < δ → seqArbTrader
      (fun k => δ * η ≤ P k (env.jointClaim k a) - payoff510 a * P k (env.actClaim k a))
      id (reveal a) (jointUpperLeg env a (payoff510 a)) ∈ 𝒯)
    (hmem_lo : ∀ a δ, 0 < δ → seqArbTrader
      (fun k => δ * η ≤ payoff510 a * P k (env.actClaim k a) - P k (env.jointClaim k a))
      id (reveal a) (jointLowerLeg env a (payoff510 a)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N,
      condUtil env P fallback n .take5 < condUtil env P fallback n .take10 := by
  obtain ⟨N, hN⟩ := li_udt_selects_optimal hW hLI env payoff510 .take10 fallback η reveal
    (fun a => by cases a <;> dsimp [payoff510] <;> constructor <;> norm_num)
    hη
    (fun b hb => by
      cases b with | take5 => dsimp [payoff510]; norm_num | take10 => exact absurd rfl hb)
    hexplore hbounds hP hsettle hmem_hi hmem_lo
  exact ⟨N, fun n hn => hN n hn .take5 (by decide)⟩

/-- Actions in Newcomb's problem & Transparent Newcomb (policy-level). -/
inductive ActionNewcomb
  | oneBox
  | twoBox
deriving DecidableEq, Repr

instance : Fintype ActionNewcomb where
  elems := {.oneBox, .twoBox}
  complete a := by cases a <;> simp

/-- Normalized Newcomb payoffs under an accurate predictor Omega:
`.oneBox ↦ 1` (`$1,000,000`), `.twoBox ↦ 1 / 1000` (`$1,000`). -/
def payoffNewcomb : ActionNewcomb → R
  | .oneBox => 1
  | .twoBox => 1 / 1000

/-- **LI-UDT One-Boxes on Newcomb & Policy-Level Transparent Newcomb**:
Because Omega correlates Box B with the agent's action/policy, exploring LI-UDT learns the
counterfactual payoffs `(1, 1/1000)` and eventually strictly prefers `.oneBox`
(matching `Rati.Modal.Decision.newcomb_udt_gets_million`). -/
theorem li_newcomb_one_boxes
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (env : DecisionEnv ActionNewcomb Φ) (fallback η : R) (reveal : ActionNewcomb → ℕ → ℕ)
    (hη : 0 < η) (hexplore : ∀ a n, η ≤ P n (env.actClaim n a))
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ a k, ∀ w ∈ W.atDay (reveal a k),
      eval w (env.jointClaim k a) = payoffNewcomb a * eval w (env.actClaim k a))
    (hmem_hi : ∀ a δ, 0 < δ → seqArbTrader
      (fun k => δ * η ≤ P k (env.jointClaim k a) - payoffNewcomb a * P k (env.actClaim k a))
      id (reveal a) (jointUpperLeg env a (payoffNewcomb a)) ∈ 𝒯)
    (hmem_lo : ∀ a δ, 0 < δ → seqArbTrader
      (fun k => δ * η ≤ payoffNewcomb a * P k (env.actClaim k a) - P k (env.jointClaim k a))
      id (reveal a) (jointLowerLeg env a (payoffNewcomb a)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N,
      condUtil env P fallback n .twoBox < condUtil env P fallback n .oneBox := by
  obtain ⟨N, hN⟩ := li_udt_selects_optimal hW hLI env payoffNewcomb .oneBox fallback η reveal
    (fun a => by cases a <;> dsimp [payoffNewcomb] <;> constructor <;> norm_num)
    hη
    (fun b hb => by
      cases b with | oneBox => exact absurd rfl hb | twoBox => dsimp [payoffNewcomb]; norm_num)
    hexplore hbounds hP hsettle hmem_hi hmem_lo
  exact ⟨N, fun n hn => hN n hn .twoBox (by decide)⟩

/-- Actions in Parfit's Hitchhiker. -/
inductive ActionHitchhiker
  | pay
  | renege
deriving DecidableEq, Repr

instance : Fintype ActionHitchhiker where
  elems := {.pay, .renege}
  complete a := by cases a <;> simp

/-- Normalized Parfit's Hitchhiker payoffs: `.pay ↦ 9 / 10` (rescued minus `$100`), `.renege ↦ 0`
(stranded in the desert). -/
def payoffHitchhiker : ActionHitchhiker → R
  | .pay => 9 / 10
  | .renege => 0

/-- **LI-UDT Pays on Parfit's Hitchhiker**
(matching `Rati.Modal.Decision.hitchhiker_udt_rescued`). -/
theorem li_hitchhiker_pays
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (env : DecisionEnv ActionHitchhiker Φ) (fallback η : R) (reveal : ActionHitchhiker → ℕ → ℕ)
    (hη : 0 < η) (hexplore : ∀ a n, η ≤ P n (env.actClaim n a))
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ a k, ∀ w ∈ W.atDay (reveal a k),
      eval w (env.jointClaim k a) = payoffHitchhiker a * eval w (env.actClaim k a))
    (hmem_hi : ∀ a δ, 0 < δ → seqArbTrader
      (fun k => δ * η ≤ P k (env.jointClaim k a) - payoffHitchhiker a * P k (env.actClaim k a))
      id (reveal a) (jointUpperLeg env a (payoffHitchhiker a)) ∈ 𝒯)
    (hmem_lo : ∀ a δ, 0 < δ → seqArbTrader
      (fun k => δ * η ≤ payoffHitchhiker a * P k (env.actClaim k a) - P k (env.jointClaim k a))
      id (reveal a) (jointLowerLeg env a (payoffHitchhiker a)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N,
      condUtil env P fallback n .renege < condUtil env P fallback n .pay := by
  obtain ⟨N, hN⟩ := li_udt_selects_optimal hW hLI env payoffHitchhiker .pay fallback η reveal
    (fun a => by cases a <;> dsimp [payoffHitchhiker] <;> constructor <;> norm_num)
    hη
    (fun b hb => by
      cases b with | pay => exact absurd rfl hb | renege => dsimp [payoffHitchhiker]; norm_num)
    hexplore hbounds hP hsettle hmem_hi hmem_lo
  exact ⟨N, fun n hn => hN n hn .renege (by decide)⟩

end ClassicScenarios

/-! ### §4 Demski & Garrabrant's Two Major Obstacles for LI-UDT -/

section Obstacles

/-- Concrete claim type for the 5-and-10 Obstacle witnesses. -/
inductive Claim510
  | act (n : ℕ) (a : Action510)
  | util (n : ℕ)
  | joint (n : ℕ) (a : Action510)
deriving DecidableEq

/-- Canonical `DecisionEnv` for `Claim510`. -/
def env510 : DecisionEnv Action510 Claim510 where
  actClaim := Claim510.act
  utilClaim := Claim510.util
  jointClaim := Claim510.joint

/-- **Obstacle 1A — Zero-Probability Counterfactual Spurious Trap (No Exploration)**:
Without exploration, a deterministic greedy LI-UDT agent on 5-and-10 can be **permanently trapped
taking `$5`** (`condUtil .take10 = 0 < 1/2 = condUtil .take5` on every day `n`) under a market
`P_trap` that is **100% unexploitable against ALL traders (`Set.univ`)**!
Why? Because when the agent deterministically takes `.take5`, `act .take10` and `joint .take10`
both evaluate to `0` in every plausible world—matching `P_trap = 0`—so no trader can profit by
correcting the `0 / 0` counterfactual fallback! -/
theorem obstacle1_greedy_spurious_trap :
    ∃ (eval : Unit → Claim510 → ℚ) (P_trap : Market Claim510 ℚ),
      -- Every world satisfies the true 5-and-10 payoff relation:
      (∀ n, eval () (Claim510.act n .take5) = 1 ∧
            eval () (Claim510.act n .take10) = 0 ∧
            eval () (Claim510.util n) = 1 / 2 ∧
            eval () (Claim510.joint n .take5) = (1 / 2) * eval () (Claim510.act n .take5) ∧
            eval () (Claim510.joint n .take10) = 1 * eval () (Claim510.act n .take10)) ∧
      -- `P_trap` is a Logical Inductor against ALL traders (`Set.univ`)!
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit)) eval Set.univ P_trap ∧
      -- Yet with fallback `0`, greedy LI-UDT strictly prefers `.take5` over `.take10` FOREVER!
      (∀ n, condUtil env510 P_trap 0 n .take10 < condUtil env510 P_trap 0 n .take5) := by
  let eval : Unit → Claim510 → ℚ := fun _ c =>
    match c with
    | .act _ .take5 => 1
    | .act _ .take10 => 0
    | .util _ => 1 / 2
    | .joint _ .take5 => 1 / 2
    | .joint _ .take10 => 0
  let P_trap : Market Claim510 ℚ := fun _ c => eval () c
  refine ⟨eval, P_trap, ?_, ?_, ?_⟩
  · intro n; simp [eval]
  · intro T _ ⟨_, hhi⟩
    obtain ⟨N, w, _, hgt⟩ := hhi 0
    have hz : worldProfit P_trap eval T w N = 0 := by
      unfold worldProfit
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold dayProfit portfolioProfit Finsupp.sum
      refine Finset.sum_eq_zero fun c _ => ?_
      dsimp [P_trap]
      cases w
      ring
    linarith
  · intro n
    simp [condUtil, env510, P_trap, eval]

/-- Class of traders whose per-day `ℓ₁` share volume is uniformly bounded by some constant `M`. -/
def BoundedVolumeTraders {Φ R : Type*} [CommRing R] [LinearOrder R] : Set (Trader Φ R) :=
  { T | ∃ M : R, 0 ≤ M ∧ ∀ n, (T n).support.sum (fun φ => |T n φ|) ≤ M }

/-- **Obstacle 1B — Summable-Exploration Impossibility (Demski & Garrabrant's Trade-Off)**:
Suppose the agent tries to escape Obstacle 1A while keeping total exploration regret *finite* by
exploring `.take10` with strictly positive but **summable** probability `p_n = (1 / 2) ^ (n + 1)`
(modeled in expected-value semantics `eval () (act n .take10) = p_n`,
`eval () (joint n .take10) = 1 * p_n`).
Then the market `P_blind` that prices `act n .take10` *accurately* at `p_n > 0` yet assigns
`joint n .take10` price `0`—giving **100% wrong counterfactual expectation `condUtil n .take10 = 0`
(error `= 1`) FOREVER**—is STILL a **Logical Inductor against EVERY bounded-volume trader**!
(To force counterfactual convergence `condUtil → 1`, exploration must be *non-summable*, incurring
infinite cumulative exploration cost!) -/
theorem obstacle1_summable_exploration_blindness :
    ∃ (eval : Unit → Claim510 → ℚ) (P_blind : Market Claim510 ℚ),
      -- Strictly positive exploration `p_n = (1/2)^(n+1)` and exact 5-and-10 joint payoffs!
      (∀ n, 0 < P_blind n (Claim510.act n .take10) ∧
            eval () (Claim510.joint n .take10) = 1 * eval () (Claim510.act n .take10) ∧
            eval () (Claim510.joint n .take5) = (1 / 2) * eval () (Claim510.act n .take5)) ∧
      -- `P_blind` is unexploitable against EVERY bounded-volume trader!
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
        eval BoundedVolumeTraders P_blind ∧
      -- Yet `condUtil .take10 = 0 < 1/2 = condUtil .take5` (100% wrong!) FOREVER!
      (∀ n, condUtil env510 P_blind 0 n .take10 = 0 ∧
            condUtil env510 P_blind 0 n .take10 < condUtil env510 P_blind 0 n .take5) := by
  let p : ℕ → ℚ := fun n => (1 / 2 : ℚ) ^ (n + 1)
  let eval : Unit → Claim510 → ℚ := fun _ c =>
    match c with
    | .act n .take5 => 1 - p n
    | .act n .take10 => p n
    | .util n => (1 / 2) * (1 - p n) + p n
    | .joint n .take5 => (1 / 2) * (1 - p n)
    | .joint n .take10 => p n
  let P_blind : Market Claim510 ℚ := fun n c =>
    match c with
    | .joint k .take10 => if n ≤ k then 0 else p k
    | _ => eval () c
  have hp_pos : ∀ n, 0 < p n := fun n => pow_pos (by norm_num) _
  have hp_lt1 : ∀ n, p n < 1 := fun n => by
    dsimp [p]
    have h1 : (1 / 2 : ℚ) ^ (n + 1) ≤ (1 / 2 : ℚ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
    linarith
  have hp_anti : ∀ {n k : ℕ}, n ≤ k → p k ≤ p n := fun hnk =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hnk 1)
  refine ⟨eval, P_blind, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · simp [P_blind, eval, hp_pos n]
    · simp [eval]
    · simp [eval]
  · rintro T ⟨M, hM0, hM⟩ ⟨_, hhi⟩
    obtain ⟨N, w, _, hgt⟩ := hhi M
    cases w
    have hday_le : ∀ n, dayProfit P_blind eval T () n ≤ M * p n := by
      intro n
      have hclaim_le : ∀ c, |eval () c - P_blind n c| ≤ p n := by
        intro c
        cases c with
        | act _ a => cases a <;> simp [P_blind, (hp_pos n).le]
        | util _ => simp [P_blind, (hp_pos n).le]
        | joint k a =>
          cases a with
          | take5 => simp [P_blind, (hp_pos n).le]
          | take10 =>
            dsimp [P_blind, eval]
            split_ifs with hnk
            · rw [sub_zero, abs_of_pos (hp_pos k)]
              exact hp_anti hnk
            · simp [(hp_pos n).le]
      unfold dayProfit portfolioProfit Finsupp.sum
      calc ∑ c ∈ (T n).support, T n c * (eval () c - P_blind n c)
          ≤ ∑ c ∈ (T n).support, |T n c * (eval () c - P_blind n c)| :=
            Finset.sum_le_sum fun c _ => le_abs_self _
        _ ≤ ∑ c ∈ (T n).support, |T n c| * p n := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hclaim_le c) (abs_nonneg _)
        _ = ((T n).support.sum fun c => |T n c|) * p n := by rw [Finset.sum_mul]
        _ ≤ M * p n := mul_le_mul_of_nonneg_right (hM n) (hp_pos n).le
    have hwp_le : worldProfit P_blind eval T () N ≤ M := by
      unfold worldProfit
      calc ∑ n ∈ Finset.range (N + 1), dayProfit P_blind eval T () n
          ≤ ∑ n ∈ Finset.range (N + 1), M * p n := Finset.sum_le_sum fun n _ => hday_le n
        _ = M * ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℚ) ^ (n + 1) := by
            rw [← Finset.mul_sum]
        _ = M * (1 - (1 / 2 : ℚ) ^ (N + 1)) := by rw [Construction.sum_half_pow_succ N]
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith [hp_pos N]) hM0
        _ = M := mul_one M
    linarith
  · intro n
    have hne : (1 - p n : ℚ) ≠ 0 := ne_of_gt (sub_pos.mpr (hp_lt1 n))
    simp [condUtil, env510, P_blind, eval, hne]

/-- **Obstacle 2 — Non-Stationarity / One-Shot Decision Blindness (Demski & Garrabrant)**:
For *any* Logical Inductor `P` and *any* finite decision horizon `N₀` (e.g., all decisions made
within an agent's finite lifetime, or any single unique critical decision), replacing `P` on days
`n < N₀` by an **arbitrary adversarial market `P_adv`** (assigning `condUtil = 0` to the optimal
action and `condUtil = 1` to the worst action!) STILL produces a valid Logical Inductor against
any early-bounded trader class `𝒯`!
(Immediate corollary of `isLogicalInductorStream_of_eventually_eq` `thm:ifp`.) -/
theorem obstacle2_one_shot_blindness {Φ World R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {W : WorldStream World} {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P P_adv : Market Φ R} (N₀ : ℕ)
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (hbound : ∀ T ∈ 𝒯, ∃ C : R, 0 ≤ C ∧ ∀ i < N₀, ∀ w ∈ W.atDay 0,
      dayProfit (fun n => if n < N₀ then P_adv n else P n) eval T w i -
        dayProfit P eval T w i ≤ C) :
    let P_corrupted : Market Φ R := fun n => if n < N₀ then P_adv n else P n
    IsLogicalInductorStream W eval 𝒯 P_corrupted ∧
      (∀ n < N₀, P_corrupted n = P_adv n) := by
  intro P_corrupted
  refine ⟨?_, fun n hn => by simp [P_corrupted, hn]⟩
  refine isLogicalInductorStream_of_eventually_eq (N₀ := N₀) ?_ hbound hLI
  intro n hn
  simp [P_corrupted, not_lt.mpr hn]

end Obstacles

end Rati.LogicalInduction.Decision
