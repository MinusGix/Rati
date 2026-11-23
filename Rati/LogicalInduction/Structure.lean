/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Polish

/-!
# Structural Theory of Generalized Logical Induction: Morphisms, Sequential Arbitrage,
De Finetti Limit Coherence, Truth-Teller Non-Uniqueness, and Convexity Geometry

This module develops high-level structural unifications and standalone theorems surfaced by our
`ℝ`-free formalization of Logical Induction (`arXiv:1609.03543`):

1. **Market Morphisms & Functorial Pullbacks (`MarketMorphism`)**:
   * `isLogicalInductorStream_pullback`: Any world-stream/portfolio lift preserving `dayProfit`
     up to a positive scale `a > 0` pulls Logical Inductors back functorially.
   * Clean corollaries: `isLogicalInductorStream_antitone_traders`,
     `isLogicalInductorStream_negation_dual` (`P ↦ 1 - P`, unifying the duality proofs across
     `Introspection` and `Polish`), `isLogicalInductorStream_affine` (`P ↦ a • P + b`), and
     `isLogicalInductorStream_timeDilation` (re-indexing along any strictly monotone schedule).
2. **Sequential Wait-Until-Settled Multi-Leg Arbitrage Meta-Theorem (`seqArb_eventually_false`)**:
   * Single reusable engine unifying `timelyBuyTrader`, `selfTrustArbTrader`, `eprSellTrader`,
     and `condTrustTrader`.
   * Immediate corollary: **Iterated Expectations (`iterated_expectations_upper`, `thm:er`)**
     for multi-step deferrals `n < f₁ n < f₂ n`.
3. **Neat Standalone Epistemic & Geometric Theorems**:
   * `limit_linear_le` (**De Finetti / Limit Linear Coherence**): Combining `belief_cauchy` and
     `eventually_linear_le_cts`, every limit belief vector satisfies all rational linear
     inequalities valid on `W.atDay n`.
   * `truthTeller_zero_unexploitable` & `truthTeller_one_unexploitable` (**Truth-Teller /
     Self-Fulfilling Prophecy Non-Uniqueness**): Contrasts with `paradox_resistance` (Liar
     unique attractor `p`) and pinpoints the Löbian gap with `Rati/Modal`.
   * `probMeasure_isLogicalInductor` & `not_convex_isLogicalInductor_singleTrader`: Strictly
     positive finite probability measures are unexploitable against *all* traders (and closed
     under convex combinations), whereas against general trader classes `𝒯` the set of Logical
     Inductors is **not** convex.
-/

namespace Rati.LogicalInduction

/-! ### §1 Market Morphisms & Functorial Pullback -/

section Morphisms

variable {Φ₁ Φ₂ World₁ World₂ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
/-- Antitonicity of `IsLogicalInductorStream` in the admissible trader class `𝒯`. -/
theorem isLogicalInductorStream_antitone_traders {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {W : WorldStream World₁} {eval : World₁ → Φ₁ → R}
    {𝒯₁ 𝒯₂ : Set (Trader Φ₁ R)} {P : Market Φ₁ R}
    (hsub : 𝒯₁ ⊆ 𝒯₂) (hLI : IsLogicalInductorStream W eval 𝒯₂ P) :
    IsLogicalInductorStream W eval 𝒯₁ P :=
  fun T hT => hLI T (hsub hT)

/-- A profit-preserving morphism from market setup `(W₁, eval₁, P₁)` to `(W₂, eval₂, P₂)` up to a
positive scale `scale > 0`: lifts worlds `W₁.atDay n → W₂.atDay n` and traders `T ↦ lift T`
while scaling `worldProfit` by `scale`. -/
structure MarketMorphism (W₁ : WorldStream World₁) (eval₁ : World₁ → Φ₁ → R) (P₁ : Market Φ₁ R)
    (W₂ : WorldStream World₂) (eval₂ : World₂ → Φ₂ → R) (P₂ : Market Φ₂ R) where
  /-- Map on worlds compatible with the shrinking world streams. -/
  mapWorld : World₁ → World₂
  /-- World-stream compatibility. -/
  mapWorld_mem : ∀ N, ∀ w ∈ W₁.atDay N, mapWorld w ∈ W₂.atDay N
  /-- Lift of a trader from market `1` to market `2`. -/
  liftTrader : Trader Φ₁ R → Trader Φ₂ R
  /-- Positive profit scaling factor. -/
  scale : R
  /-- Positivity of `scale`. -/
  scale_pos : 0 < scale
  /-- Exact profit preservation identity. -/
  worldProfit_lift : ∀ T w N,
    worldProfit P₂ eval₂ (liftTrader T) (mapWorld w) N = scale * worldProfit P₁ eval₁ T w N

/-- **Functorial Pullback of Logical Inductors**: Any `MarketMorphism` whose `liftTrader` maps
`𝒯₁` into `𝒯₂` (and whose image covers `W₂` via `mapWorld` for downside bounds) pulls
`IsLogicalInductorStream` back from `(W₂, eval₂, P₂)` to `(W₁, eval₁, P₁)`. -/
theorem isLogicalInductorStream_pullback
    {W₁ : WorldStream World₁} {eval₁ : World₁ → Φ₁ → R} {P₁ : Market Φ₁ R}
    {W₂ : WorldStream World₂} {eval₂ : World₂ → Φ₂ → R} {P₂ : Market Φ₂ R}
    (F : MarketMorphism W₁ eval₁ P₁ W₂ eval₂ P₂)
    {𝒯₁ : Set (Trader Φ₁ R)} {𝒯₂ : Set (Trader Φ₂ R)}
    (hlift_mem : ∀ T ∈ 𝒯₁, F.liftTrader T ∈ 𝒯₂)
    (hdown : ∀ T ∈ 𝒯₁, BoundedBelowStream W₁ eval₁ P₁ T →
      BoundedBelowStream W₂ eval₂ P₂ (F.liftTrader T))
    (hLI₂ : IsLogicalInductorStream W₂ eval₂ 𝒯₂ P₂) :
    IsLogicalInductorStream W₁ eval₁ 𝒯₁ P₁ := by
  intro T hT ⟨hlo₁, hhi₁⟩
  apply hLI₂ (F.liftTrader T) (hlift_mem T hT)
  refine ⟨hdown T hT hlo₁, fun M => ?_⟩
  obtain ⟨N, w, hw, hgt⟩ := hhi₁ (M / F.scale)
  refine ⟨N, F.mapWorld w, F.mapWorld_mem N w hw, ?_⟩
  rw [F.worldProfit_lift T w N]
  have h1 := (div_lt_iff₀ F.scale_pos).mp hgt
  linarith

/-- **Affine Reparameterization / Negation Duality**: Scaling claims and prices by `a : R` and
shifting by `b : Φ₁ → R` preserves `IsLogicalInductorStream` (taking `a = -1, b = 1` recovers
the `1 - P` negation duality used across `Introspection` and `Polish`!). -/
theorem isLogicalInductorStream_affine
    {W : WorldStream World₁} {eval : World₁ → Φ₁ → R} {P : Market Φ₁ R}
    {𝒯₁ 𝒯₂ : Set (Trader Φ₁ R)}
    (a : R) (b : Φ₁ → R)
    (hmem : ∀ T ∈ 𝒯₁, (fun n => a • T n) ∈ 𝒯₂)
    (hLI : IsLogicalInductorStream W eval 𝒯₂ P) :
    IsLogicalInductorStream W (fun w φ => a * eval w φ + b φ) 𝒯₁
      (fun n φ => a * P n φ + b φ) := by
  let eval' : World₁ → Φ₁ → R := fun w φ => a * eval w φ + b φ
  let P' : Market Φ₁ R := fun n φ => a * P n φ + b φ
  have hprof : ∀ T w N,
      worldProfit P eval (fun n => a • T n) w N = worldProfit P' eval' T w N := by
    intro T w N
    unfold worldProfit
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold dayProfit
    rw [portfolioProfit_smul]
    unfold portfolioProfit Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => by dsimp [P', eval']; ring
  let F : MarketMorphism W eval' P' W eval P :=
    { mapWorld := id
      mapWorld_mem := fun _ _ hw => hw
      liftTrader := fun T n => a • T n
      scale := 1
      scale_pos := zero_lt_one
      worldProfit_lift := fun T w N => by rw [one_mul]; exact hprof T w N }
  refine isLogicalInductorStream_pullback F hmem ?_ hLI
  intro T _ ⟨B, hB⟩
  exact ⟨B, fun N w hw => by dsimp [F]; rw [hprof]; exact hB N w hw⟩

/-- **Negation Duality (`P ↦ 1 - P`, `eval ↦ 1 - eval`, `T ↦ -T`)** as a 1-line corollary of
`isLogicalInductorStream_affine`. -/
theorem isLogicalInductorStream_negation_dual
    {W : WorldStream World₁} {eval : World₁ → Φ₁ → R} {P : Market Φ₁ R}
    {𝒯₁ 𝒯₂ : Set (Trader Φ₁ R)}
    (hmem : ∀ T ∈ 𝒯₁, (fun n => -(T n)) ∈ 𝒯₂)
    (hLI : IsLogicalInductorStream W eval 𝒯₂ P) :
    IsLogicalInductorStream W (fun w φ => 1 - eval w φ) 𝒯₁ (fun n φ => 1 - P n φ) := by
  have h := isLogicalInductorStream_affine (W := W) (eval := eval) (P := P)
    (-1 : R) (fun _ => (1 : R))
    (fun T hT => by simpa using hmem T hT) hLI
  have hev : (fun w φ => (-1 : R) * eval w φ + 1) = (fun w φ => 1 - eval w φ) := by
    funext w φ; ring
  have hP : (fun n φ => (-1 : R) * P n φ + 1) = (fun n φ => 1 - P n φ) := by
    funext n φ; ring
  rwa [hev, hP] at h

/-- **Time-Dilation / Sub-Stream Pullback**: Re-indexing a world stream and market along any
strictly monotone schedule `f : ℕ → ℕ` pulls Logical Inductors back via the sparse embedded
trader that places `T i` on day `f i` and `0` elsewhere! -/
noncomputable def embedTrader (f : ℕ → ℕ) (T : Trader Φ₁ R) : Trader Φ₁ R :=
  fun n => ∑ i ∈ (Finset.range (n + 1)).filter (fun i => f i = n), T i

theorem isLogicalInductorStream_timeDilation
    {W : WorldStream World₁} {eval : World₁ → Φ₁ → R} {P : Market Φ₁ R}
    (f : ℕ → ℕ) (hf : StrictMono f)
    {𝒯₁ 𝒯₂ : Set (Trader Φ₁ R)}
    (hmem : ∀ T ∈ 𝒯₁, embedTrader f T ∈ 𝒯₂)
    (hLI : IsLogicalInductorStream W eval 𝒯₂ P) :
    IsLogicalInductorStream
      ⟨fun n => W.atDay (f n), fun _ _ h => W.anti (hf.monotone h)⟩
      eval 𝒯₁ (fun n => P (f n)) := by
  let Wf : WorldStream World₁ := ⟨fun n => W.atDay (f n), fun _ _ h => W.anti (hf.monotone h)⟩
  let Pf : Market Φ₁ R := fun n => P (f n)
  have hdp_sum : ∀ (n : ℕ) (s : Finset ℕ) (g : ℕ → Portfolio Φ₁ R) (w : World₁),
      portfolioProfit P eval (∑ i ∈ s, g i) w n = ∑ i ∈ s, portfolioProfit P eval (g i) w n := by
    intro n s g w
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, portfolioProfit_add, ih, Finset.sum_insert ha]
  have hprof_eq : ∀ T w M,
      worldProfit P eval (embedTrader f T) w (f M) = worldProfit Pf eval T w M := by
    intro T w M
    unfold worldProfit
    have hstep : ∀ n ∈ Finset.range (f M + 1),
        dayProfit P eval (embedTrader f T) w n =
          ∑ i ∈ Finset.range (M + 1), if f i = n then dayProfit Pf eval T w i else 0 := by
      intro n hn
      have hnM : n ≤ f M := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      unfold dayProfit embedTrader
      rw [hdp_sum, ← Finset.sum_filter]
      have hset : (Finset.range (n + 1)).filter (fun i => f i = n) =
          (Finset.range (M + 1)).filter (fun i => f i = n) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hfi⟩
          have hle : i ≤ M := hf.le_iff_le.mp (by omega)
          exact ⟨by omega, hfi⟩
        · rintro ⟨_, hfi⟩
          have hle : i ≤ f i := hf.id_le i
          exact ⟨by omega, hfi⟩
      rw [hset]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hfi : f i = n := (Finset.mem_filter.mp hi).2
      unfold portfolioProfit
      simp [Pf, hfi]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiM : i ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hmem_f : f i ∈ Finset.range (f M + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hf.monotone hiM))
    rw [Finset.sum_ite_eq]
    simp [hmem_f]
  intro T hT ⟨⟨B, hB⟩, hhi⟩
  apply hLI (embedTrader f T) (hmem T hT)
  constructor
  · refine ⟨max B 0, fun N w hw => ?_⟩
    by_cases hN0 : N < f 0
    · have hz : worldProfit P eval (embedTrader f T) w N = 0 := by
        unfold worldProfit
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        unfold dayProfit embedTrader
        have hempty : (Finset.range (n + 1)).filter (fun i => f i = n) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro ⟨_, hfi⟩
          have := hf.monotone (Nat.zero_le i)
          omega
        rw [hempty]; simp
      rw [hz]; linarith [le_max_right B 0]
    · have hex : ∃ m, N < f m := ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self N) (hf.id_le (N + 1))⟩
      classical
      let m := Nat.find hex
      have hm_gt : N < f m := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0] at hm_gt
        omega
      let k := m - 1
      have hfk_le : f k ≤ N := not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
      have hfk1_gt : N < f (k + 1) := by dsimp [k]; rwa [Nat.sub_add_cancel hm_pos]
      have hsame : worldProfit P eval (embedTrader f T) w N =
          worldProfit P eval (embedTrader f T) w (f k) := by
        unfold worldProfit
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hfk_le 1)]
        have hzero : ∑ n ∈ Finset.Ico (f k + 1) (N + 1),
            dayProfit P eval (embedTrader f T) w n = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hlo := (Finset.mem_Ico.mp hn).1
          have hhi' := (Finset.mem_Ico.mp hn).2
          unfold dayProfit embedTrader
          have hempty : (Finset.range (n + 1)).filter (fun i => f i = n) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            rintro ⟨_, hfi⟩
            by_cases hik : i ≤ k
            · have := hf.monotone hik; omega
            · have := hf.monotone (by omega : k + 1 ≤ i); omega
          rw [hempty]; simp
        rw [hzero, add_zero]
      rw [hsame, hprof_eq T w k]
      have hwk : w ∈ Wf.atDay k := W.anti hfk_le hw
      linarith [hB k w hwk, le_max_left B 0]
  · intro M
    obtain ⟨k, w, hw, hgt⟩ := hhi M
    exact ⟨f k, w, hw, by rwa [hprof_eq]⟩

end Morphisms

/-! ### §2 Sequential Wait-Until-Settled Multi-Leg Arbitrage Meta-Theorem -/

section SequentialArbitrage

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Next ready day for a generic sequential wait-until-settled multi-leg arbitrage trader:
after opening a trade on day `n`, stays silent until `max (horizon n + 1) (reveal n + 1)`. -/
def seqArbReady (openPred : ℕ → Prop) [DecidablePred openPred]
    (horizon reveal : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if seqArbReady openPred horizon reveal n ≤ n ∧ openPred n then
      max (horizon n + 1) (reveal n + 1)
    else
      seqArbReady openPred horizon reveal n

/-- Predicate indicating that a new multi-leg arbitrage trade is opened on day `n`. -/
def seqArbOpen (openPred : ℕ → Prop) [DecidablePred openPred]
    (horizon reveal : ℕ → ℕ) (n : ℕ) : Prop :=
  seqArbReady openPred horizon reveal n ≤ n ∧ openPred n

instance (openPred : ℕ → Prop) [DecidablePred openPred] (horizon reveal : ℕ → ℕ) :
    DecidablePred (seqArbOpen openPred horizon reveal) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Generic sequential wait-until-settled trader executing finite-horizon multi-leg sub-traders
`leg k` (each supported on days `≥ k`) whenever `seqArbOpen` fires on day `k`. -/
noncomputable def seqArbTrader (openPred : ℕ → Prop) [DecidablePred openPred]
    (horizon reveal : ℕ → ℕ) (leg : ℕ → Trader Φ R) : Trader Φ R :=
  fun n => ∑ k ∈ (Finset.range (n + 1)).filter (seqArbOpen openPred horizon reveal), leg k n

theorem seqArbReady_mono (openPred : ℕ → Prop) [DecidablePred openPred]
    (horizon reveal : ℕ → ℕ) (hhor : ∀ k, k ≤ horizon k) :
    Monotone (seqArbReady openPred horizon reveal) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ih ?_
    change seqArbReady openPred horizon reveal k ≤
      if seqArbReady openPred horizon reveal k ≤ k ∧ openPred k then
        max (horizon k + 1) (reveal k + 1)
      else seqArbReady openPred horizon reveal k
    split_ifs with h
    · have := hhor k
      exact le_trans h.1 (le_trans (by omega : k ≤ horizon k + 1) (le_max_left _ _))
    · exact le_rfl

theorem seqArbOpen_sep (openPred : ℕ → Prop) [DecidablePred openPred]
    (horizon reveal : ℕ → ℕ) (hhor : ∀ k, k ≤ horizon k) {n₁ n₂ : ℕ}
    (h1 : seqArbOpen openPred horizon reveal n₁)
    (h2 : seqArbOpen openPred horizon reveal n₂) (hlt : n₁ < n₂) :
    horizon n₁ < n₂ ∧ reveal n₁ < n₂ := by
  have hnext : max (horizon n₁ + 1) (reveal n₁ + 1) =
      seqArbReady openPred horizon reveal (n₁ + 1) := by
    simp [seqArbReady, h1.1, h1.2]
  have hmono := seqArbReady_mono openPred horizon reveal hhor (Nat.succ_le_of_lt hlt)
  have h1' : horizon n₁ + 1 ≤ n₂ := le_trans (le_max_left _ _) (hnext ▸ le_trans hmono h2.1)
  have h2' : reveal n₁ + 1 ≤ n₂ := le_trans (le_max_right _ _) (hnext ▸ le_trans hmono h2.1)
  exact ⟨by omega, by omega⟩

theorem seqArbOpen_inf (openPred : ℕ → Prop) [DecidablePred openPred]
    (horizon reveal : ℕ → ℕ) (hinf : ∀ N, ∃ n ≥ N, openPred n) :
    ∀ N, ∃ n ≥ N, seqArbOpen openPred horizon reveal n := by
  intro N
  let B := max N (seqArbReady openPred horizon reveal N)
  obtain ⟨m, hm, hpm⟩ := hinf B
  have hex : ∃ d, openPred (B + d) := ⟨m - B, by rwa [Nat.add_sub_of_le hm]⟩
  let d := Nat.find hex
  have hd_spec : openPred (B + d) := Nat.find_spec hex
  by_cases hprev : ∃ k, N ≤ k ∧ k < B + d ∧ seqArbOpen openPred horizon reveal k
  · rcases hprev with ⟨k, hNk, _, hbk⟩
    exact ⟨k, hNk, hbk⟩
  · push Not at hprev
    have hconst : ∀ j ≤ B + d - N,
        seqArbReady openPred horizon reveal (N + j) = seqArbReady openPred horizon reveal N := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hprev_eq := ih (Nat.le_of_succ_le hj)
        have hnb : ¬ seqArbOpen openPred horizon reveal (N + j) :=
          hprev (N + j) (by omega) (by omega)
        have hnb' : ¬ (seqArbReady openPred horizon reveal (N + j) ≤ N + j ∧
            openPred (N + j)) := hnb
        change (if seqArbReady openPred horizon reveal (N + j) ≤ N + j ∧ openPred (N + j) then
            max (horizon (N + j) + 1) (reveal (N + j) + 1)
          else seqArbReady openPred horizon reveal (N + j)) =
          seqArbReady openPred horizon reveal N
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnb'), hprev_eq]
    have hready : seqArbReady openPred horizon reveal (B + d) =
        seqArbReady openPred horizon reveal N := by
      have h := hconst (B + d - N) le_rfl
      have heq : N + (B + d - N) = B + d := by omega
      rwa [heq] at h
    refine ⟨B + d, by omega, ?_, hd_spec⟩
    rw [hready]
    exact le_trans (le_max_right N _) (Nat.le_add_right B d)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Exact cumulative profit grouping of `seqArbTrader` by open day `k ≤ N`. -/
theorem worldProfit_seqArb (P : Market Φ R) (eval : World → Φ → R)
    (openPred : ℕ → Prop) [DecidablePred openPred]
    (horizon reveal : ℕ → ℕ) (leg : ℕ → Trader Φ R)
    (hsupp : ∀ k n, n < k → leg k n = 0) (w : World) (N : ℕ) :
    worldProfit P eval (seqArbTrader openPred horizon reveal leg) w N =
      ∑ k ∈ (Finset.range (N + 1)).filter (seqArbOpen openPred horizon reveal),
        worldProfit P eval (leg k) w N := by
  have hdp_sum : ∀ (n : ℕ) (s : Finset ℕ) (g : ℕ → Portfolio Φ R),
      portfolioProfit P eval (∑ i ∈ s, g i) w n = ∑ i ∈ s, portfolioProfit P eval (g i) w n := by
    intro n s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, portfolioProfit_add, ih, Finset.sum_insert ha]
  unfold worldProfit
  have hstep : ∀ n ∈ Finset.range (N + 1),
      dayProfit P eval (seqArbTrader openPred horizon reveal leg) w n =
        ∑ k ∈ (Finset.range (N + 1)).filter (seqArbOpen openPred horizon reveal),
          dayProfit P eval (leg k) w n := by
    intro n hn
    have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    unfold dayProfit seqArbTrader
    rw [hdp_sum]
    have hsplit : (Finset.range (N + 1)).filter (seqArbOpen openPred horizon reveal) =
        (Finset.range (n + 1)).filter (seqArbOpen openPred horizon reveal) ∪
        (Finset.Ico (n + 1) (N + 1)).filter (seqArbOpen openPred horizon reveal) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have hlt : k < N + 1 ↔ k < n + 1 ∨ n + 1 ≤ k ∧ k < N + 1 := by omega
      tauto
    have hdisj : Disjoint
        ((Finset.range (n + 1)).filter (seqArbOpen openPred horizon reveal))
        ((Finset.Ico (n + 1) (N + 1)).filter (seqArbOpen openPred horizon reveal)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk2).1).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ k ∈ (Finset.Ico (n + 1) (N + 1)).filter (seqArbOpen openPred horizon reveal),
        portfolioProfit P eval (leg k n) w n = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hnk : n < k := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1; omega
      simp [hsupp k n hnk]
    rw [hzero, add_zero]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]

/-- **Sequential Wait-Until-Settled Multi-Leg Arbitrage Meta-Theorem**:
If a finite-horizon trade family `leg k` (supported on days `≥ k`) has:
1. Uniform single-trade downside risk `-B` while open (`k ≤ N`), and
2. Settled profit `≥ ε > 0` once `horizon k ≤ N` and `reveal k ≤ N` whenever `openPred k` holds,
then on any logical inductor containing `seqArbTrader`, `openPred n` holds only finitely often! -/
theorem seqArb_eventually_false [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (openPred : ℕ → Prop) [DecidablePred openPred]
    (horizon reveal : ℕ → ℕ) (hhor : ∀ k, k ≤ horizon k)
    (leg : ℕ → Trader Φ R) (hsupp : ∀ k n, n < k → leg k n = 0)
    {B ε : R} (hB0 : 0 ≤ B) (hε : 0 < ε)
    (hrisk : ∀ k N, k ≤ N → ∀ w ∈ W.atDay N, -B ≤ worldProfit P eval (leg k) w N)
    (hsettled : ∀ k N, horizon k ≤ N → reveal k ≤ N → openPred k →
      ∀ w ∈ W.atDay N, ε ≤ worldProfit P eval (leg k) w N)
    (hmem : seqArbTrader openPred horizon reveal leg ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ openPred n := by
  by_contra hnot
  push Not at hnot
  let T := seqArbTrader openPred horizon reveal leg
  have hinf := seqArbOpen_inf openPred horizon reveal hnot
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨B, fun N w hw => ?_⟩
    rw [worldProfit_seqArb P eval openPred horizon reveal leg hsupp w N]
    let S := (Finset.range (N + 1)).filter (seqArbOpen openPred horizon reveal)
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
      have hm_open : seqArbOpen openPred horizon reveal m := (Finset.mem_filter.mp hm_mem).2
      rw [← Finset.add_sum_erase S _ hm_mem]
      have hprev : 0 ≤ ∑ k ∈ S.erase m, worldProfit P eval (leg k) w N := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
        have hlt : k < m := lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
        have hk_open : seqArbOpen openPred horizon reveal k := (Finset.mem_filter.mp hk_mem).2
        have ⟨h1, h2⟩ := seqArbOpen_sep openPred horizon reveal hhor hk_open hm_open hlt
        exact le_trans hε.le (hsettled k N (by omega) (by omega) hk_open.2 w hw)
      linarith [hrisk m N hm_le w hw]
    · change -B ≤ ∑ k ∈ S, worldProfit P eval (leg k) w N
      rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      linarith
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨t, ht⟩ := Archimedean.arch (M + B) hε
    obtain ⟨N₀, hN₀⟩ :=
      exists_card_filter_range_ge (seqArbOpen openPred horizon reveal) hinf (t + 2)
    refine ⟨N₀, ?_⟩
    rw [worldProfit_seqArb P eval openPred horizon reveal leg hsupp w₀ N₀]
    let S := (Finset.range (N₀ + 1)).filter (seqArbOpen openPred horizon reveal)
    have hScard : t + 2 ≤ S.card := hN₀
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_le : m ≤ N₀ := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hm_open : seqArbOpen openPred horizon reveal m := (Finset.mem_filter.mp hm_mem).2
    rw [← Finset.add_sum_erase S _ hm_mem]
    have hprev : (((S.erase m).card : ℕ) : R) * ε ≤
        ∑ k ∈ S.erase m, worldProfit P eval (leg k) w₀ N₀ := by
      calc (((S.erase m).card : ℕ) : R) * ε = ∑ _k ∈ S.erase m, ε := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
          have hlt : k < m := lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
          have hk_open : seqArbOpen openPred horizon reveal k := (Finset.mem_filter.mp hk_mem).2
          have ⟨h1, h2⟩ := seqArbOpen_sep openPred horizon reveal hhor hk_open hm_open hlt
          exact hsettled k N₀ (by omega) (by omega) hk_open.2 w₀ (W.limit_subset N₀ hw₀)
    have hcard : t + 1 ≤ (S.erase m).card := by rw [Finset.card_erase_of_mem hm_mem]; omega
    have ht' : M + B ≤ (t : R) * ε := by simpa [nsmul_eq_mul] using ht
    have h1 : M + B < ((t + 1 : ℕ) : R) * ε := by push_cast; linarith
    have h2 : ((t + 1 : ℕ) : R) * ε ≤ (((S.erase m).card : ℕ) : R) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hε.le
    linarith [hrisk m N₀ hm_le w₀ (W.limit_subset N₀ hw₀)]
  exact hLI T hmem (exploitsStream_of_limit_unbounded hlo hhi)

/-- **Iterated Expectations (`thm:er`, `arXiv:1609.03543`) as a Clean Corollary of
`seqArb_eventually_false`**:
For any two-step deferral chain `k < f₁ k < f₂ k`, if `midExp k` settles to `P (f₁ k) (futExp k)`
and `futExp k` settles to `P (f₂ k) (X k)` by day `reveal k`, then eventually
`P k (midExp k) - P k (X k) < ε`!
(On day `k`, buys `+1` of `X k` and sells `-1` of `midExp k`; on day `f₁ k`, sells `-1` of
`futExp k`; on day `f₂ k`, sells `-1` of `X k`. Every `eval w` cancels identically!) -/
noncomputable def iteratedExpLeg (X midExp futExp : ℕ → Φ) (f₁ f₂ : ℕ → ℕ) (k : ℕ) : Trader Φ R :=
  fun n =>
    (if n = k then Finsupp.single (X k) 1 + Finsupp.single (midExp k) (-1) else 0) +
    (if n = f₁ k then Finsupp.single (futExp k) (-1) else 0) +
    (if n = f₂ k then Finsupp.single (X k) (-1) else 0)

theorem iterated_expectations_upper [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (X midExp futExp : ℕ → Φ) (f₁ f₂ reveal : ℕ → ℕ)
    (hf₁ : ∀ k, k < f₁ k) (hf₂ : ∀ k, f₁ k < f₂ k)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle₁ : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (midExp k) = P (f₁ k) (futExp k))
    (hsettle₂ : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (futExp k) = P (f₂ k) (X k))
    {ε : R} (hε : 0 < ε)
    (hmem : seqArbTrader (fun k => ε ≤ P k (midExp k) - P k (X k)) f₂ reveal
      (iteratedExpLeg X midExp futExp f₁ f₂) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n (midExp n) - P n (X n) < ε := by
  have hwp_leg : ∀ k N w, k ≤ N →
      worldProfit P eval (iteratedExpLeg X midExp futExp f₁ f₂ k) w N =
        ((eval w (X k) - P k (X k)) + (P k (midExp k) - eval w (midExp k))) +
        (if f₁ k ≤ N then P (f₁ k) (futExp k) - eval w (futExp k) else 0) +
        (if f₂ k ≤ N then P (f₂ k) (X k) - eval w (X k) else 0) := by
    intro k N w hkN
    unfold worldProfit
    have hsplit : ∀ n ∈ Finset.range (N + 1),
        dayProfit P eval (iteratedExpLeg X midExp futExp f₁ f₂ k) w n =
          (if n = k then (eval w (X k) - P k (X k)) + (P k (midExp k) - eval w (midExp k)) else 0) +
          (if n = f₁ k then P (f₁ k) (futExp k) - eval w (futExp k) else 0) +
          (if n = f₂ k then P (f₂ k) (X k) - eval w (X k) else 0) := by
      intro n _
      unfold dayProfit iteratedExpLeg
      rw [portfolioProfit_add, portfolioProfit_add]
      congr 1
      · congr 1
        · split_ifs with h
          · subst h; rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single]; ring
          · simp
        · split_ifs with h
          · subst h; rw [portfolioProfit_single]; ring
          · simp
      · split_ifs with h
        · subst h; rw [portfolioProfit_single]; ring
        · simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)
    simp only [hk_mem, ↓reduceIte, Finset.mem_range, Nat.lt_succ_iff]
  have hnot := seqArb_eventually_false hW hLI
    (fun k => ε ≤ P k (midExp k) - P k (X k)) f₂ reveal (fun k => le_trans (hf₁ k).le (hf₂ k).le)
    (iteratedExpLeg X midExp futExp f₁ f₂)
    (fun k n hnk => by
      have h1 : n ≠ k := by omega
      have h2 : n ≠ f₁ k := by have := hf₁ k; omega
      have h3 : n ≠ f₂ k := by have := hf₁ k; have := hf₂ k; omega
      simp [iteratedExpLeg, h1, h2, h3])
    (B := 4) (by norm_num) hε
    (fun k N hkN w hw => by
      rw [hwp_leg k N w hkN]
      have h1 : -1 ≤ eval w (X k) - P k (X k) := by
        linarith [(hbounds N w hw (X k)).1, (hP k (X k)).2]
      have h2 : -1 ≤ P k (midExp k) - eval w (midExp k) := by
        linarith [(hP k (midExp k)).1, (hbounds N w hw (midExp k)).2]
      have h3 : -1 ≤ if f₁ k ≤ N then P (f₁ k) (futExp k) - eval w (futExp k) else 0 := by
        split_ifs
        · linarith [(hP (f₁ k) (futExp k)).1, (hbounds N w hw (futExp k)).2]
        · linarith
      have h4 : -1 ≤ if f₂ k ≤ N then P (f₂ k) (X k) - eval w (X k) else 0 := by
        split_ifs
        · linarith [(hP (f₂ k) (X k)).1, (hbounds N w hw (X k)).2]
        · linarith
      linarith)
    (fun k N hf₂N hrevN hop w hw => by
      have hkN : k ≤ N := le_trans (le_trans (hf₁ k).le (hf₂ k).le) hf₂N
      have hf₁N : f₁ k ≤ N := le_trans (hf₂ k).le hf₂N
      rw [hwp_leg k N w hkN, ite_eq_left_iff.mpr (fun h => absurd hf₁N h),
        ite_eq_left_iff.mpr (fun h => absurd hf₂N h),
        hsettle₁ k w (W.anti hrevN hw), hsettle₂ k w (W.anti hrevN hw)]
      linarith)
    hmem
  rcases hnot with ⟨N, hN⟩
  exact ⟨N, fun n hn => lt_of_not_ge (hN n hn)⟩

end SequentialArbitrage

/-! ### §3 Neat Epistemic & Geometric Theorems -/

section NeatTheorems

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **De Finetti / Limit Linear Coherence**:
If `P n φ` converges to `L φ` for every claim `φ ∈ port.support`, and `port` satisfies the linear
upper bound `∑ q * eval w φ ≤ bound` on `W.atDay n` (for `n ≥ t`), then the limit belief vector
`L` satisfies the **exact** inequality `∑ q * L φ ≤ bound`! (Combined with `belief_cauchy`, this
places every limit point of a logical inductor inside the closed convex hull of `W.limit`.) -/
theorem limit_linear_le [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (port : Portfolio Φ R) (L : Φ → R) (bound : R) (t : ℕ)
    (hworld : ∀ n ≥ t, ∀ w ∈ W.atDay n, port.sum (fun φ q => q * eval w φ) ≤ bound)
    (hconv : ∀ φ ∈ port.support, ∀ δ : R, 0 < δ → ∃ N, ∀ n ≥ N, |P n φ - L φ| < δ)
    (hmem : ∀ ε : R, 0 < ε → shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (port.sum (fun φ q => q * P n φ)) (bound + ε / 2))
        (-port)) ∈ 𝒯) :
    port.sum (fun φ q => q * L φ) ≤ bound := by
  by_contra hgt
  push Not at hgt
  let ε : R := (port.sum (fun φ q => q * L φ) - bound) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := eventually_linear_le_cts hW hLI port bound t hworld hε (hmem ε hε)
  -- Make `|∑ q * (P n φ - L φ)| < ε` for large `n`!
  let M : R := port.support.sum (fun φ => |port φ|) + 1
  have hM : 0 < M := by
    have hnn : 0 ≤ port.support.sum (fun φ => |port φ|) :=
      Finset.sum_nonneg fun φ _ => abs_nonneg _
    linarith
  have hconv_all : ∀ s : Finset Φ, s ⊆ port.support →
      ∃ N, ∀ n ≥ N, ∀ φ ∈ s, |P n φ - L φ| < ε / M := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a s ha ih =>
      intro hsub
      obtain ⟨Na, hNa⟩ := hconv a (hsub (Finset.mem_insert_self a s)) (ε / M) (div_pos hε hM)
      obtain ⟨Ns, hNs⟩ := ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)
      refine ⟨max Na Ns, fun n hn φ hφ => ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | hφs
      · exact hNa n (le_trans (le_max_left Na Ns) hn)
      · exact hNs n (le_trans (le_max_right Na Ns) hn) φ hφs
  obtain ⟨N₂, hN₂⟩ := hconv_all port.support Finset.Subset.rfl
  let n := max N₁ N₂
  have hPn := hN₁ n (le_max_left N₁ N₂)
  have hdiff : |port.sum (fun φ q => q * P n φ) - port.sum (fun φ q => q * L φ)| ≤
      (port.support.sum (fun φ => |port φ|)) * (ε / M) := by
    unfold Finsupp.sum
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    calc |∑ φ ∈ port.support, (port φ * P n φ - port φ * L φ)|
        ≤ ∑ φ ∈ port.support, |port φ * P n φ - port φ * L φ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ φ ∈ port.support, |port φ| * (ε / M) := by
          refine Finset.sum_le_sum fun φ hφ => ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hN₂ n (le_max_right N₁ N₂) φ hφ).le (abs_nonneg _)
  have hlt_ε : (port.support.sum (fun φ => |port φ|)) * (ε / M) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hM]
    have : port.support.sum (fun φ => |port φ|) < M := by dsimp [M]; linarith
    have := mul_lt_mul_of_pos_right this hε
    linarith
  have h1 := (abs_le.mp hdiff).1
  dsimp [ε] at h1 hlt_ε hPn
  linarith

/-- **Truth-Teller / Self-Fulfilling Prophecy Non-Uniqueness (Zero Equilibrium)**:
Unlike the Liar sequence `χ n ↔ (P n (χ n) < p)` which forces `P n (χ n) → p`
(`paradox_resistance`), the self-fulfilling Truth-Teller `τ n ↔ (p ≤ P n (τ n))` (for `p > 0`)
admits `P n (τ n) = 0` as a **completely unexploitable** market against *all* traders (`Set.univ`)!
(Because when `P = 0`, `τ n` is genuinely false in every world, so every trade earns `0`!) -/
theorem truthTeller_zero_unexploitable
    (p : R) (hp : 0 < p) (W : WorldStream World) (eval : World → Φ → R)
    (hTT : ∀ w φ, eval w φ = if p ≤ (0 : R) then 1 else 0) :
    IsLogicalInductorStream W eval Set.univ (fun _ _ => (0 : R)) := by
  intro T _ ⟨_, hhi⟩
  obtain ⟨N, w, _, hgt⟩ := hhi 0
  have hz : worldProfit (fun _ _ => (0 : R)) eval T w N = 0 := by
    unfold worldProfit
    refine Finset.sum_eq_zero fun n _ => ?_
    unfold dayProfit portfolioProfit Finsupp.sum
    refine Finset.sum_eq_zero fun φ _ => ?_
    dsimp only
    rw [hTT w φ, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp))]
    ring
  linarith

/-- **Truth-Teller / Self-Fulfilling Prophecy Non-Uniqueness (One Equilibrium)**:
Dually, for `p ≤ 1`, the same self-fulfilling Truth-Teller `τ n ↔ (p ≤ P n (τ n))` ALSO admits
`P n (τ n) = 1` as a completely unexploitable market against *all* traders (`Set.univ`)!
Together with `truthTeller_zero_unexploitable`, this shows that Logical Induction alone does not
select between the `0` and `1` fixed points of a self-fulfilling prophecy (unlike Löb's theorem
in `Rati/Modal`). -/
theorem truthTeller_one_unexploitable
    (p : R) (hp : p ≤ 1) (W : WorldStream World) (eval : World → Φ → R)
    (hTT : ∀ w φ, eval w φ = if p ≤ (1 : R) then 1 else 0) :
    IsLogicalInductorStream W eval Set.univ (fun _ _ => (1 : R)) := by
  intro T _ ⟨_, hhi⟩
  obtain ⟨N, w, _, hgt⟩ := hhi 0
  have hz : worldProfit (fun _ _ => (1 : R)) eval T w N = 0 := by
    unfold worldProfit
    refine Finset.sum_eq_zero fun n _ => ?_
    unfold dayProfit portfolioProfit Finsupp.sum
    refine Finset.sum_eq_zero fun φ _ => ?_
    dsimp only
    rw [hTT w φ, ite_eq_left_iff.mpr (fun h => absurd hp h)]
    ring
  linarith

/-- **Strictly Positive Finite Probability Measures Are Unexploitable Against All Traders**:
For any finite nonempty set of worlds `S : Finset World` and strictly positive weights `μ` on `S`,
the constant market `P n φ = (∑ w ∈ S, μ w * eval w φ) / (∑ w ∈ S, μ w)` is a Logical Inductor
against `Set.univ` (ALL traders) on `WorldStream.const (S : Set World)`!
(In particular, convex combinations of strictly positive measures remain Logical Inductors.) -/
theorem probMeasure_isLogicalInductor
    (S : Finset World) (μ : World → R) (hμ_pos : ∀ w ∈ S, 0 < μ w)
    (eval : World → Φ → R) :
    let Z : R := ∑ w ∈ S, μ w
    IsLogicalInductorStream (WorldStream.const (S : Set World)) eval Set.univ
      (fun _ φ => (∑ w ∈ S, μ w * eval w φ) / Z) := by
  classical
  intro Z T _ ⟨⟨B, hB⟩, hhi⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨_, w, hw, _⟩ := hhi 0
    exact ⟨w, hw⟩
  have hZ : 0 < Z := Finset.sum_pos hμ_pos hS_ne
  let P : Market Φ R := fun _ φ => (∑ w ∈ S, μ w * eval w φ) / Z
  -- Expected profit across `S` under `μ` is identically `0` on every day!
  have hexp0 : ∀ N, ∑ w ∈ S, μ w * worldProfit P eval T w N = 0 := by
    intro N
    have hday0 : ∀ n, ∑ w ∈ S, μ w * dayProfit P eval T w n = 0 := by
      intro n
      unfold dayProfit portfolioProfit Finsupp.sum
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun φ _ => ?_
      have hfac : ∑ w ∈ S, μ w * (T n φ * (eval w φ - P n φ)) =
          T n φ * ((∑ w ∈ S, μ w * eval w φ) - (∑ w ∈ S, μ w) * P n φ) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hfac]
      have hZP : (∑ w ∈ S, μ w) * P n φ = ∑ w ∈ S, μ w * eval w φ := by
        dsimp [P, Z]
        exact mul_div_cancel₀ _ (ne_of_gt hZ)
      rw [hZP, sub_self, mul_zero]
    unfold worldProfit
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun n _ => hday0 n
  -- Pick the minimum weight `μ_min > 0` on `S`; then `worldProfit ≤ (Z / μ_min) * max B 0`!
  obtain ⟨w_min, hw_min, hmin⟩ := S.exists_min_image μ hS_ne
  have hμmin : 0 < μ w_min := hμ_pos w_min hw_min
  let B' : R := max B 0
  obtain ⟨N, w₀, hw₀, hgt⟩ := hhi ((Z / μ w_min) * B')
  have hsum0 := hexp0 N
  rw [← Finset.add_sum_erase S (fun w => μ w * worldProfit P eval T w N) hw₀] at hsum0
  have herase_ge : -((∑ w ∈ S.erase w₀, μ w) * B') ≤
      ∑ w ∈ S.erase w₀, μ w * worldProfit P eval T w N := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    have hwS : w ∈ S := Finset.mem_of_mem_erase hw
    have hBw : -B' ≤ worldProfit P eval T w N := by
      have := hB N w hwS
      have : B ≤ B' := le_max_left B 0
      linarith
    have := mul_le_mul_of_nonneg_left hBw (hμ_pos w hwS).le
    linarith
  have hsum_leZ : ∑ w ∈ S.erase w₀, μ w ≤ Z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun w hw _ => (hμ_pos w hw).le)
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hμw₀_ge : μ w_min ≤ μ w₀ := hmin w₀ hw₀
  have hμw₀_pos : 0 < μ w₀ := hμ_pos w₀ hw₀
  have hprof_le : worldProfit P eval T w₀ N ≤ (Z / μ w_min) * B' := by
    have h1 : μ w₀ * worldProfit P eval T w₀ N ≤ Z * B' := by
      have : (∑ w ∈ S.erase w₀, μ w) * B' ≤ Z * B' := mul_le_mul_of_nonneg_right hsum_leZ hB'_nn
      linarith
    have h2 : worldProfit P eval T w₀ N ≤ (Z / μ w₀) * B' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμw₀_pos]
      linarith
    have h3 : Z / μ w₀ ≤ Z / μ w_min :=
      div_le_div_of_nonneg_left hZ.le hμmin hμw₀_ge
    exact le_trans h2 (mul_le_mul_of_nonneg_right h3 hB'_nn)
  linarith

/-- **Non-Convexity of Logical Inductors Against General Trader Classes `𝒯`**:
Even on a single world and a single claim, there exist two markets `P₁, P₂` neither of which is
exploited by `T`, yet their midpoint `(1 / 2) • (P₁ + P₂)` *is* exploited by `T`!
(Intuitively: `T` is unbounded below on `P₁` and unbounded below on `P₂` on opposite parity days,
so it exploits neither individually, while the oscillations cancel in the average leaving steady
linear profit.) -/
theorem not_convex_isLogicalInductor_singleTrader :
    ∃ (P₁ P₂ : Market Unit ℚ) (T : Trader Unit ℚ),
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
        (fun _ _ => (0 : ℚ)) {T} P₁ ∧
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
        (fun _ _ => (0 : ℚ)) {T} P₂ ∧
      ¬ IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
        (fun _ _ => (0 : ℚ)) {T} (fun n φ => (1 / 2 : ℚ) * P₁ n φ + (1 / 2 : ℚ) * P₂ n φ) := by
  -- Choose `a_N = N + (-1)^N * 2N` and `b_N = N - (-1)^N * 2N`, so `a_N + b_N = 2N`,
  -- with `T n = single () 1` and `eval = 0`, so `worldProfit P T () N = -∑_{n ≤ N} P n ()`.
  let a : ℕ → ℚ := fun N => (N : ℚ) + (-1 : ℚ) ^ N * (2 * (N : ℚ))
  let b : ℕ → ℚ := fun N => (N : ℚ) - (-1 : ℚ) ^ N * (2 * (N : ℚ))
  let P₁ : Market Unit ℚ := fun n _ => -(if n = 0 then a 0 else a n - a (n - 1))
  let P₂ : Market Unit ℚ := fun n _ => -(if n = 0 then b 0 else b n - b (n - 1))
  let T : Trader Unit ℚ := fun _ => Finsupp.single () 1
  have hwp : ∀ (g : ℕ → ℚ) (N : ℕ),
      worldProfit (fun n _ => -(if n = 0 then g 0 else g n - g (n - 1)))
        (fun (_ : Unit) (_ : Unit) => (0 : ℚ)) T () N = g N := by
    intro g N
    induction N with
    | zero =>
      rw [worldProfit_zero]
      simp [dayProfit, T]
    | succ N ih =>
      rw [worldProfit_succ, ih]
      simp [dayProfit, T]
  refine ⟨P₁, P₂, T, ?_, ?_, ?_⟩
  · -- `T` does not exploit `P₁`: on odd `N = 2k + 1`, `a N = -N → -∞` (not bounded below!)
    intro T' hT' ⟨⟨B, hB⟩, _⟩
    rw [Set.mem_singleton_iff] at hT'; subst hT'
    obtain ⟨k, hk⟩ := exists_nat_gt B
    have hodd := hB (2 * k + 1) () trivial
    rw [hwp a (2 * k + 1)] at hodd
    have hpow : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    dsimp [a] at hodd
    rw [hpow] at hodd
    push_cast at hodd
    linarith
  · -- `T` does not exploit `P₂`: on even `N = 2k`, `b N = -N → -∞` (not bounded below!)
    intro T' hT' ⟨⟨B, hB⟩, _⟩
    rw [Set.mem_singleton_iff] at hT'; subst hT'
    obtain ⟨k, hk⟩ := exists_nat_gt B
    have heven := hB (2 * k) () trivial
    rw [hwp b (2 * k)] at heven
    have hpow : (-1 : ℚ) ^ (2 * k) = 1 := by
      rw [pow_mul]; norm_num
    dsimp [b] at heven
    rw [hpow] at heven
    push_cast at heven
    linarith
  · -- On the midpoint `(1/2) P₁ + (1/2) P₂`, `worldProfit = (a N + b N) / 2 = N` → exploits!
    intro hLI
    apply hLI T (Set.mem_singleton T)
    have hmid : ∀ N,
        worldProfit (fun n φ => (1 / 2 : ℚ) * P₁ n φ + (1 / 2 : ℚ) * P₂ n φ)
          (fun (_ : Unit) (_ : Unit) => (0 : ℚ)) T () N = (N : ℚ) := by
      intro N
      have hlin : worldProfit (fun n φ => (1 / 2 : ℚ) * P₁ n φ + (1 / 2 : ℚ) * P₂ n φ)
          (fun (_ : Unit) (_ : Unit) => (0 : ℚ)) T () N =
          (1 / 2 : ℚ) * worldProfit P₁ (fun _ _ => 0) T () N +
          (1 / 2 : ℚ) * worldProfit P₂ (fun _ _ => 0) T () N := by
        unfold worldProfit
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp [dayProfit, T]; ring
      rw [hlin, hwp a N, hwp b N]
      dsimp [a, b]
      ring
    constructor
    · exact ⟨0, fun N _ _ => by rw [hmid N]; positivity⟩
    · intro M
      obtain ⟨N, hN⟩ := exists_nat_gt M
      exact ⟨N, (), trivial, by rw [hmid N]; exact hN⟩

end NeatTheorems

end Rati.LogicalInduction
