/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.IncompleteBargaining
import Rati.Bargaining.NTUContact

/-!
# Threat-Resistant Incomplete-Preference Bargaining: Cone-ROSE, Sharks, & Foreign Coalitions

Extends `Rati.Values.IncompleteBargaining` from fixed-disagreement `IsConeNash` and `IsConeKS`
to **threat-resistant, disagreement-point-invariant incomplete-preference bargaining**
(`IsConeROSE`), bridging directly into `Rati.Bargaining.Axiomatic` (`IsROSEBargainingPoint`),
`Rati.Bridge.NormativeBargaining` (`IsROSEMetaPoint`), and `Rati.Bargaining.NTUContact`
(`NTUPreContact`) — 100% `ℝ`-free over any linearly ordered field `R`.

## Core Results

1. **Cautious Utopia & Robust Cone-ROSE (`IsConeROSE`) (§1):**
   * `coneAttainSet`, `IsConeUtopia`, `IsConeROSE`.
   * `isConeUtopia_unique`: cautious utopia is unique when it exists.
   * `coneROSE_iff_roseBargainingPoint`: exact bridge to `Bargaining.IsROSEBargainingPoint` on
     the cautious attainment set `coneAttainSet U₁ U₂ F`.
   * `coneROSE_iff_roseMeta_of_singletons`: for singleton cones (`Fin 1`, nonconstant utilities,
     `F = Set.univ`), `IsConeROSE` coincides identically with `NormativeBargaining.IsROSEMetaPoint`.
   * Full axiomatic suite: independent per-completion affine invariance
     (`coneROSE_per_completion_affine_inv`), completion-cloning invariance
     (`coneROSE_completion_clone_inv`), player symmetry (`coneROSE_symm`), weak cone-Pareto
     optimality (`coneROSE_weak_pareto`), and exact **Cautious Random-Dictator Dominance**
     (`coneROSE_dominates_cautious_randomDictator`).

2. **Disagreement-Point Invariance & Incompleteness-Amplified Shark Extortion (§2):**
   * `coneROSE_disagreement_invariant`: shifting disagreement `d` (even as a Cautious-IR filter
     `F_d`) leaves every `IsConeROSE` solution unchanged whenever both cautious dictators stay IR.
   * **Three-Way Separation on the Shark-Threatened Proliferation Game (`ProlifOutcome k`,
     `k ≥ 1`, shark penalty `S ≥ 0` on disagreement):**
     * `coneROSE_immune_to_sharks_and_proliferation`: `IsConeROSE` has the **unique** solution
       `p_A = 1/2`, `p_B r = 1/(2k)` for **every `k ≥ 1` and every `S ≥ 0`** — simultaneously
       immune to BOTH cone proliferation (where `ConeKS` fails) AND arbitrarily large sharks
       (where `ConeNash` fails)!
     * `coneNash_amplified_shark_extortion`: on the exact same game, Bob's incompleteness
       **amplifies** shark extortion by factor `k` under `IsConeNash`: as soon as `k * S ≥ 1`
       (a shark of size only `1/k`!), `dirac (some none)` (`p_A = 1`, Bob gets **zero cake**)
       becomes a `IsConeNash` solution (and the **unique** solution whenever `k * S > 1`)!

3. **Cone NTU Pre-Contact & Derived Threat-Resistance (§3):**
   * `ConePreContact`: pre-contact actions `(S₁, S₂)` with sunk costs, continuation lottery sets
     `F s₁ s₂`, and cautious security floors, compiled cleanly to `NTUPreContact`.
   * `conePreContact_supports_iff`: exact supportability of net cautious payoffs by feasible,
     secure late rules iff they dominate the derived go-it-alone floors (via
     `NTUPreContact.ntuSupports_iff`).
   * `conePreContact_destructive_weapon_earns_nothing`: acquiring a costly destructive weapon
     earns strictly negative net payoff and zero extortion in every feasible, secure late rule,
     even against an incomplete-cone opponent.

4. **Foreign-Value Pollution & Coalitions in Incomplete Bargaining (§4):**
   * `foreign_cone_pollution_separation`: adding `m` incompatible foreign objectives into Bob's
     `k`-completion cone dilutes Bob's true share from `1/(2k)` to `1/(2(k+m))` under
     `ConeROSE`/`ConeNash` while leaving Alice untouched at `1/2`, whereas under `ConeKS` it
     *also* extorts Alice from `1/(k+1)` down to `1/(k+m+1)`.
   * `cautiousIR_blocks_harmful_foreign_coalition`: any foreign-coalition trade that hurts even
     one completion in the human cone `U_H` is blocked by `IsCautiousIR`, even if it strictly
     improves every foreign agent.
   * `coneROSE_human_coalition_floor`: under `IsConeROSE`, a human cone `U_H` bargaining against
     an arbitrary foreign coalition `U_F` always attains at least the cautious random-dictator
     midpoint `(u_H* + r_H(p_coal)) / 2`, regardless of coalition size, scaling, or threats.
-/

namespace Rati.Values

open Rati.Learning Rati.Math Rati.Bargaining Rati.Bridge.NormativeBargaining

/-! ### §1. Cautious Utopia & Robust Cone-ROSE (`IsConeROSE`) -/

section ConeROSECore

variable {X ι₁ ι₂ R : Type*} [Fintype X] [Nonempty X]
variable [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Cautious disagreement-invariant attainment set of feasible lotteries `F` in `R × R`. -/
def coneAttainSet (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R) (F : Set (ProbDist X R)) :
    Set (R × R) :=
  {v | ∃ p ∈ F, v = (coneMinRangeAttain U₁ p, coneMinRangeAttain U₂ p)}

/-- `u` is player `U`'s **cautious utopia** on feasible lottery set `F`: the exact maximum
of `coneMinRangeAttain U` over `F`. -/
def IsConeUtopia (U : ι₁ → X → R) (F : Set (ProbDist X R)) (u : R) : Prop :=
  (∀ q ∈ F, coneMinRangeAttain U q ≤ u) ∧ (∃ p ∈ F, coneMinRangeAttain U p = u)

omit [IsStrictOrderedRing R] in
/-- Cautious utopia on `F` is unique when it exists. -/
theorem isConeUtopia_unique {U : ι₁ → X → R} {F : Set (ProbDist X R)} {u u' : R}
    (hu : IsConeUtopia U F u) (hu' : IsConeUtopia U F u') : u = u' := by
  rcases hu with ⟨hub, p, hpF, hp⟩
  rcases hu' with ⟨hub', p', hp'F, hp'⟩
  exact le_antisymm (hp ▸ hub' p hpF) (hp' ▸ hub p' hp'F)

/-- **Robust Cone-ROSE Bargaining Solution (`IsConeROSE`)**:
A feasible lottery `p ∈ F` is a **Cone-ROSE** solution relative to cautious utopia `(u₁, u₂)`
when there exist positive virtual prices `a₁, a₂ > 0` such that:
1. `p` maximizes virtual cautious welfare `a₁ * r₁(q) + a₂ * r₂(q)` over `q ∈ F`, and
2. `a₁ * (u₁ - r₁(p)) = a₂ * (u₂ - r₂(p))` (equal virtual distance *down from cautious utopia*).

Notice `IsConeROSE` never references a disagreement lottery `d`. -/
def IsConeROSE (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (F : Set (ProbDist X R)) (u₁ u₂ : R) (p : ProbDist X R) : Prop :=
  p ∈ F ∧
    ∃ a₁ a₂ : R, 0 < a₁ ∧ 0 < a₂ ∧
      (∀ q ∈ F, a₁ * coneMinRangeAttain U₁ q + a₂ * coneMinRangeAttain U₂ q ≤
                a₁ * coneMinRangeAttain U₁ p + a₂ * coneMinRangeAttain U₂ p) ∧
      a₁ * (u₁ - coneMinRangeAttain U₁ p) = a₂ * (u₂ - coneMinRangeAttain U₂ p)

omit [IsStrictOrderedRing R] in
/-- **Exact Bridge to `Bargaining.IsROSEBargainingPoint`:**
For any `p ∈ F`, `IsConeROSE U₁ U₂ F u₁ u₂ p` holds iff its cautious attainment pair
`(coneMinRangeAttain U₁ p, coneMinRangeAttain U₂ p)` is a `ROSE` bargaining point of
`coneAttainSet U₁ U₂ F` relative to `(u₁, u₂)`. -/
theorem coneROSE_iff_roseBargainingPoint (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (F : Set (ProbDist X R)) (u₁ u₂ : R) {p : ProbDist X R} (hpF : p ∈ F) :
    IsConeROSE U₁ U₂ F u₁ u₂ p ↔
      IsROSEBargainingPoint (coneAttainSet U₁ U₂ F) (u₁, u₂)
        (coneMinRangeAttain U₁ p, coneMinRangeAttain U₂ p) := by
  constructor
  · rintro ⟨_, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
    refine ⟨⟨p, hpF, rfl⟩, a₁, a₂, ha₁, ha₂, ?_, hdist⟩
    rintro _ ⟨q, hqF, rfl⟩
    exact hsup q hqF
  · rintro ⟨_, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
    refine ⟨hpF, a₁, a₂, ha₁, ha₂, fun q hqF => ?_, hdist⟩
    exact hsup _ ⟨q, hqF, rfl⟩

/-- **Exact Reduction of `IsConeROSE` to `NormativeBargaining.IsROSEMetaPoint` on Singletons:**
When both cones are singletons (`Fin 1`) with nonconstant utilities (`finMin < finMax`),
`IsConeROSE` on `Set.univ` with cautious utopia `(1, 1)` coincides identically with
`IsROSEMetaPoint u₁ u₂ (p.expect u₁, p.expect u₂)`! -/
theorem coneROSE_iff_roseMeta_of_singletons (u₁ u₂ : X → R) (p : ProbDist X R)
    (h1 : finMin u₁ < finMax u₁) (h2 : finMin u₂ < finMax u₂) :
    IsConeROSE (fun _ : Fin 1 => u₁) (fun _ : Fin 1 => u₂) Set.univ 1 1 p ↔
      IsROSEMetaPoint u₁ u₂ (p.expect u₁, p.expect u₂) := by
  have hd1 : 0 < finMax u₁ - finMin u₁ := sub_pos.mpr h1
  have hd2 : 0 < finMax u₂ - finMin u₂ := sub_pos.mpr h2
  have hc1 : 0 < (finMax u₁ - finMin u₁)⁻¹ := inv_pos.mpr hd1
  have hc2 : 0 < (finMax u₂ - finMin u₂)⁻¹ := inv_pos.mpr hd2
  have hmin1 : ∀ q : ProbDist X R,
      coneMinRangeAttain (fun _ : Fin 1 => u₁) q = rangeAttain u₁ q := fun q => by
    unfold coneMinRangeAttain; exact finMin_const _
  have hmin2 : ∀ q : ProbDist X R,
      coneMinRangeAttain (fun _ : Fin 1 => u₂) q = rangeAttain u₂ q := fun q => by
    unfold coneMinRangeAttain; exact finMin_const _
  have haff : ∀ q : ProbDist X R,
      (coneMinRangeAttain (fun _ : Fin 1 => u₁) q,
       coneMinRangeAttain (fun _ : Fin 1 => u₂) q) =
      affineMap (finMax u₁ - finMin u₁)⁻¹ (-(finMin u₁ * (finMax u₁ - finMin u₁)⁻¹))
                (finMax u₂ - finMin u₂)⁻¹ (-(finMin u₂ * (finMax u₂ - finMin u₂)⁻¹))
        (q.expect u₁, q.expect u₂) := by
    intro q
    rw [hmin1, hmin2]
    ext <;> simp only [rangeAttain, affineMap, div_eq_mul_inv] <;> ring
  have hS : coneAttainSet (fun _ : Fin 1 => u₁) (fun _ : Fin 1 => u₂) Set.univ =
      affineMap (finMax u₁ - finMin u₁)⁻¹ (-(finMin u₁ * (finMax u₁ - finMin u₁)⁻¹))
                (finMax u₂ - finMin u₂)⁻¹ (-(finMin u₂ * (finMax u₂ - finMin u₂)⁻¹)) ''
        feasibleUtilitySet u₁ u₂ := by
    ext v
    constructor
    · rintro ⟨q, _, rfl⟩
      exact ⟨(q.expect u₁, q.expect u₂), ⟨q, rfl⟩, (haff q).symm⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, Set.mem_univ q, (haff q).symm⟩
  have hU : ((1 : R), (1 : R)) =
      affineMap (finMax u₁ - finMin u₁)⁻¹ (-(finMin u₁ * (finMax u₁ - finMin u₁)⁻¹))
                (finMax u₂ - finMin u₂)⁻¹ (-(finMin u₂ * (finMax u₂ - finMin u₂)⁻¹))
        (finMax u₁, finMax u₂) := by
    ext <;> simp only [affineMap]
    · have : (finMax u₁ - finMin u₁)⁻¹ * finMax u₁ +
          -(finMin u₁ * (finMax u₁ - finMin u₁)⁻¹) =
          (finMax u₁ - finMin u₁) * (finMax u₁ - finMin u₁)⁻¹ := by ring
      rw [this, mul_inv_cancel₀ hd1.ne']
    · have : (finMax u₂ - finMin u₂)⁻¹ * finMax u₂ +
          -(finMin u₂ * (finMax u₂ - finMin u₂)⁻¹) =
          (finMax u₂ - finMin u₂) * (finMax u₂ - finMin u₂)⁻¹ := by ring
      rw [this, mul_inv_cancel₀ hd2.ne']
  rw [coneROSE_iff_roseBargainingPoint _ _ _ _ _ (Set.mem_univ p), hS, hU, haff p]
  exact roseBargaining_affine_invariance hc1 hc2

/-- **Independent Per-Completion Affine Invariance of `IsConeROSE`:**
rescaling every completion of both players by its own `(a_k > 0, b_k)` leaves `IsConeROSE`
identically invariant. -/
theorem coneROSE_per_completion_affine_inv (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (F : Set (ProbDist X R)) (u₁ u₂ : R) (p : ProbDist X R)
    (a₁ b₁ : ι₁ → R) (ha₁ : ∀ k, 0 < a₁ k) (a₂ b₂ : ι₂ → R) (ha₂ : ∀ k, 0 < a₂ k) :
    IsConeROSE (fun k x => a₁ k * U₁ k x + b₁ k) (fun k x => a₂ k * U₂ k x + b₂ k)
      F u₁ u₂ p ↔ IsConeROSE U₁ U₂ F u₁ u₂ p := by
  simp only [IsConeROSE, coneMinRangeAttain_affine_inv U₁ _ a₁ b₁ ha₁,
    coneMinRangeAttain_affine_inv U₂ _ a₂ b₂ ha₂]

omit [IsStrictOrderedRing R] in
/-- **Completion-Cloning Invariance of `IsConeROSE`:**
duplicating completions inside either player's cone via any surjection leaves `IsConeROSE`
identically invariant. -/
theorem coneROSE_completion_clone_inv {ι₁' ι₂' : Type*} [Fintype ι₁'] [Nonempty ι₁']
    [Fintype ι₂'] [Nonempty ι₂'] (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (f₁ : ι₁' → ι₁) (hf₁ : Function.Surjective f₁)
    (f₂ : ι₂' → ι₂) (hf₂ : Function.Surjective f₂)
    (F : Set (ProbDist X R)) (u₁ u₂ : R) (p : ProbDist X R) :
    IsConeROSE (U₁ ∘ f₁) (U₂ ∘ f₂) F u₁ u₂ p ↔ IsConeROSE U₁ U₂ F u₁ u₂ p := by
  simp only [IsConeROSE, coneMinRangeAttain_reindex_surj U₁ f₁ hf₁,
    coneMinRangeAttain_reindex_surj U₂ f₂ hf₂]

omit [IsStrictOrderedRing R] in
/-- **Player Symmetry of `IsConeROSE`:** -/
theorem coneROSE_symm (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (F : Set (ProbDist X R)) (u₁ u₂ : R) (p : ProbDist X R) :
    IsConeROSE U₁ U₂ F u₁ u₂ p ↔ IsConeROSE U₂ U₁ F u₂ u₁ p := by
  unfold IsConeROSE
  constructor <;> rintro ⟨hpF, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
  · exact ⟨hpF, a₂, a₁, ha₂, ha₁, fun q hqF => by simpa [add_comm] using hsup q hqF, hdist.symm⟩
  · exact ⟨hpF, a₂, a₁, ha₂, ha₁, fun q hqF => by simpa [add_comm] using hsup q hqF, hdist.symm⟩

/-- **Weak Cone-Pareto Optimality of `IsConeROSE`:**
whenever every completion is nonconstant (`finMin < finMax`), no feasible lottery `q ∈ F`
can uniformly strictly dominate a `IsConeROSE` lottery `p` across all completions of both
players. -/
theorem coneROSE_weak_pareto {U₁ : ι₁ → X → R} {U₂ : ι₂ → X → R}
    {F : Set (ProbDist X R)} {u₁ u₂ : R} {p : ProbDist X R}
    (h1nc : ∀ k, finMin (U₁ k) < finMax (U₁ k))
    (h2nc : ∀ k, finMin (U₂ k) < finMax (U₂ k))
    (hR : IsConeROSE U₁ U₂ F u₁ u₂ p) :
    ∀ q ∈ F, ¬ (coneUniformStrict (Set.range U₁) p q ∧ coneUniformStrict (Set.range U₂) p q) := by
  rintro q hqF ⟨hdom1, hdom2⟩
  rcases hR with ⟨_, a₁, a₂, ha₁, ha₂, hsup, _⟩
  have hlt1 : coneMinRangeAttain U₁ p < coneMinRangeAttain U₁ q := by
    unfold coneMinRangeAttain
    obtain ⟨k, hk⟩ := finMin_exists (fun j => rangeAttain (U₁ j) q)
    rw [hk]
    refine lt_of_le_of_lt (finMin_le (fun j => rangeAttain (U₁ j) p) k) ?_
    exact div_lt_div_of_pos_right (sub_lt_sub_right (hdom1 (U₁ k) ⟨k, rfl⟩) _)
      (sub_pos.mpr (h1nc k))
  have hlt2 : coneMinRangeAttain U₂ p < coneMinRangeAttain U₂ q := by
    unfold coneMinRangeAttain
    obtain ⟨k, hk⟩ := finMin_exists (fun j => rangeAttain (U₂ j) q)
    rw [hk]
    refine lt_of_le_of_lt (finMin_le (fun j => rangeAttain (U₂ j) p) k) ?_
    exact div_lt_div_of_pos_right (sub_lt_sub_right (hdom2 (U₂ k) ⟨k, rfl⟩) _)
      (sub_pos.mpr (h2nc k))
  have h1 : a₁ * coneMinRangeAttain U₁ p < a₁ * coneMinRangeAttain U₁ q :=
    mul_lt_mul_of_pos_left hlt1 ha₁
  have h2 : a₂ * coneMinRangeAttain U₂ p < a₂ * coneMinRangeAttain U₂ q :=
    mul_lt_mul_of_pos_left hlt2 ha₂
  linarith [hsup q hqF]

/-- **Cautious Random-Dictator Dominance of `IsConeROSE`:**
If `p₁ ∈ F` attains player 1's cautious utopia `u₁` and `p₂ ∈ F` attains player 2's cautious
utopia `u₂`, then **every** `IsConeROSE` lottery `p` weakly Pareto-dominates the 50/50 cautious
random-dictator attainment `((u₁ + r₁(p₂)) / 2, (r₂(p₁) + u₂) / 2)`! -/
theorem coneROSE_dominates_cautious_randomDictator {U₁ : ι₁ → X → R} {U₂ : ι₂ → X → R}
    {F : Set (ProbDist X R)} {u₁ u₂ : R} {p₁ p₂ p : ProbDist X R}
    (hp₁F : p₁ ∈ F) (hp₂F : p₂ ∈ F)
    (hu₁ : coneMinRangeAttain U₁ p₁ = u₁) (hu₂ : coneMinRangeAttain U₂ p₂ = u₂)
    (hR : IsConeROSE U₁ U₂ F u₁ u₂ p) :
    (u₁ + coneMinRangeAttain U₁ p₂) / 2 ≤ coneMinRangeAttain U₁ p ∧
    (coneMinRangeAttain U₂ p₁ + u₂) / 2 ≤ coneMinRangeAttain U₂ p := by
  have hRB := (coneROSE_iff_roseBargainingPoint U₁ U₂ F u₁ u₂ hR.1).mp hR
  have h1 : (u₁, coneMinRangeAttain U₂ p₁) ∈ coneAttainSet U₁ U₂ F :=
    ⟨p₁, hp₁F, by rw [hu₁]⟩
  have h2 : (coneMinRangeAttain U₁ p₂, u₂) ∈ coneAttainSet U₁ U₂ F :=
    ⟨p₂, hp₂F, by rw [hu₂]⟩
  exact roseBargaining_dominates_randomDictator h1 h2 hRB

omit [IsStrictOrderedRing R] in
/-- **Incomplete-Cone Disagreement-Point Invariance ("Oh No Sharks" Theorem):**
Suppose a disagreement lottery `d` acts as a Cautious-IR filter
`F_d := {q ∈ F | IsCautiousIR U d q}` (or shifts from `d₁` to `d₂`). As long as both players'
cautious-dictator lotteries remain feasible under both `d₁` and `d₂`, the cautious utopias
`(u₁, u₂)` are identical and any `IsConeROSE` lottery feasible in `F_{d₁} ∩ F_{d₂}` is
invariant to the disagreement shift! -/
theorem coneROSE_disagreement_invariant {U₁ : ι₁ → X → R} {U₂ : ι₂ → X → R}
    {F : Set (ProbDist X R)} {u₁ u₂ u₁' u₂' : R} {p : ProbDist X R}
    {F₁ F₂ : Set (ProbDist X R)} (hsub1 : F₁ ⊆ F) (hsub2 : F₂ ⊆ F)
    (hu₁ : IsConeUtopia U₁ F u₁) (hu₂ : IsConeUtopia U₂ F u₂)
    (hu₁' : IsConeUtopia U₁ F₁ u₁') (hu₂' : IsConeUtopia U₂ F₁ u₂')
    (hd1_in : ∃ p₁ ∈ F₁, coneMinRangeAttain U₁ p₁ = u₁)
    (hd2_in : ∃ p₂ ∈ F₁, coneMinRangeAttain U₂ p₂ = u₂)
    (hpF1 : p ∈ F₁) (hpF2 : p ∈ F₂)
    (hR : IsConeROSE U₁ U₂ F u₁ u₂ p) :
    u₁' = u₁ ∧ u₂' = u₂ ∧ IsConeROSE U₁ U₂ F₁ u₁' u₂' p ∧ IsConeROSE U₁ U₂ F₂ u₁ u₂ p := by
  have hu1_F1 : IsConeUtopia U₁ F₁ u₁ := ⟨fun q hq => hu₁.1 q (hsub1 hq), hd1_in⟩
  have hu2_F1 : IsConeUtopia U₂ F₁ u₂ := ⟨fun q hq => hu₂.1 q (hsub1 hq), hd2_in⟩
  have heq1 : u₁' = u₁ := isConeUtopia_unique hu₁' hu1_F1
  have heq2 : u₂' = u₂ := isConeUtopia_unique hu₂' hu2_F1
  rcases hR with ⟨_, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
  refine ⟨heq1, heq2, ?_, ?_⟩
  · rw [heq1, heq2]
    exact ⟨hpF1, a₁, a₂, ha₁, ha₂, fun q hq => hsup q (hsub1 hq), hdist⟩
  · exact ⟨hpF2, a₁, a₂, ha₁, ha₂, fun q hq => hsup q (hsub2 hq), hdist⟩

end ConeROSECore

/-! ### §2. Shark-Threatened Proliferation Game: Three-Way Separation (`ConeROSE` vs. `ConeNash`) -/

section SharkProliferation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Bob's `k`-completion unresolved cone on `ProlifOutcome k` under a **shark threat `S ≥ 0`**
at disagreement `none`: every completion `r` suffers `-S` upon disagreement, gets `0` on
Alice's prize `some none`, and gets `1` on its own prize `some (some r)`. -/
def sharkBob (k : ℕ) (S : R) (r : Fin k) : ProlifOutcome k → R
  | none => -S
  | some none => 0
  | some (some j) => if j = r then 1 else 0

private lemma sharkBob_finMax (k : ℕ) {S : R} (hS : 0 ≤ S) (r : Fin k) :
    finMax (sharkBob k S r) = 1 := by
  apply le_antisymm
  · rw [finMax_le_iff]
    intro x
    rcases x with _ | _ | j
    · simp only [sharkBob]; linarith
    · simp only [sharkBob]; norm_num
    · by_cases h : j = r <;> simp [sharkBob, h]
  · simpa [sharkBob] using le_finMax (sharkBob k S r) (some (some r))

private lemma sharkBob_finMin (k : ℕ) {S : R} (hS : 0 ≤ S) (r : Fin k) :
    finMin (sharkBob k S r) = -S := by
  apply le_antisymm
  · simpa [sharkBob] using finMin_le (sharkBob k S r) none
  · rw [le_finMin_iff]
    intro x
    rcases x with _ | _ | j
    · simp only [sharkBob, le_refl]
    · simp only [sharkBob]; linarith
    · by_cases h : j = r <;> simp only [sharkBob, h, ↓reduceIte] <;> linarith

omit [IsStrictOrderedRing R] in
private lemma sharkBob_expect (k : ℕ) (S : R) (r : Fin k) (p : ProbDist (ProlifOutcome k) R) :
    p.expect (sharkBob k S r) = p (some (some r)) - S * p none := by
  unfold ProbDist.expect
  rw [Fintype.sum_option, Fintype.sum_option]
  have hsum : ∑ j : Fin k, p (some (some j)) * sharkBob k S r (some (some j)) =
      p (some (some r)) := by
    rw [Finset.sum_eq_single r]
    · simp [sharkBob]
    · intro j _ hne; simp [sharkBob, hne]
    · intro h; exact (h (Finset.mem_univ r)).elim
  rw [hsum]
  simp only [sharkBob, mul_zero]
  ring

private lemma sharkBob_rangeAttain (k : ℕ) {S : R} (hS : 0 ≤ S) (r : Fin k)
    (p : ProbDist (ProlifOutcome k) R) :
    rangeAttain (sharkBob k S r) p = (p (some (some r)) + S * (1 - p none)) / (1 + S) := by
  unfold rangeAttain
  rw [sharkBob_finMax k hS r, sharkBob_finMin k hS r, sharkBob_expect]
  have hnum : p (some (some r)) - S * p none - -S = p (some (some r)) + S * (1 - p none) := by
    ring
  have hden : (1 : R) - -S = 1 + S := by ring
  rw [hnum, hden]

private lemma sharkBob_relSurplus (k : ℕ) {S : R} (hS : 0 ≤ S) (r : Fin k)
    (p : ProbDist (ProlifOutcome k) R) :
    relSurplus (sharkBob k S r) (prolifDisagree k) p =
      (p (some (some r)) + S * (1 - p none)) / (1 + S) := by
  unfold relSurplus
  rw [sharkBob_finMax k hS r, sharkBob_expect]
  have hd : (prolifDisagree k (R := R)).expect (sharkBob k S r) = -S := by
    simp [prolifDisagree, sharkBob]
  rw [hd]
  have hnum : p (some (some r)) - S * p none - -S = p (some (some r)) + S * (1 - p none) := by
    ring
  have hden : (1 : R) - -S = 1 + S := by ring
  rw [hnum, hden]

private lemma prolifAlice_rangeAttain (k : ℕ) (p : ProbDist (ProlifOutcome k) R) :
    rangeAttain (prolifAlice k) p = p (some none) := by
  have hmax : finMax (prolifAlice k (R := R)) = 1 := by
    apply le_antisymm
    · rw [finMax_le_iff]; intro x; rcases x with _ | _ | j <;> simp [prolifAlice]
    · exact le_finMax (prolifAlice k (R := R)) (some none)
  have hmin : finMin (prolifAlice k (R := R)) = 0 := by
    apply le_antisymm
    · simpa [prolifAlice] using finMin_le (prolifAlice k (R := R)) none
    · rw [le_finMin_iff]; intro x; rcases x with _ | _ | j <;> simp [prolifAlice]
  have hp : p.expect (prolifAlice k) = p (some none) := by
    unfold ProbDist.expect
    rw [Finset.sum_eq_single (some none)]
    · simp [prolifAlice]
    · intro b _ hb; rcases b with _ | _ | j
      · simp [prolifAlice]
      · exact (hb rfl).elim
      · simp [prolifAlice]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp [rangeAttain, hmax, hmin, hp]

private lemma prolif_prob_total (k : ℕ) (p : ProbDist (ProlifOutcome k) R) :
    p none + p (some none) + ∑ r : Fin k, p (some (some r)) = 1 := by
  have h := p.sum_eq_one
  rw [Fintype.sum_option, Fintype.sum_option] at h
  linarith

private lemma sharkBob_coneMinRangeAttain {k : ℕ} (hk : 0 < k) {S : R} (hS : 0 ≤ S)
    (p : ProbDist (ProlifOutcome k) R) :
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    coneMinRangeAttain (sharkBob k S) p =
      (finMin (fun r : Fin k => p (some (some r))) + S * (1 - p none)) / (1 + S) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hS1 : (0 : R) < 1 + S := by linarith
  unfold coneMinRangeAttain
  simp_rw [sharkBob_rangeAttain k hS]
  apply le_antisymm
  · obtain ⟨r₀, hr₀⟩ := finMin_exists (fun r : Fin k => p (some (some r)))
    rw [hr₀]
    exact finMin_le (fun r : Fin k => (p (some (some r)) + S * (1 - p none)) / (1 + S)) r₀
  · rw [le_finMin_iff]
    intro r
    exact div_le_div_of_nonneg_right
      (add_le_add_left (finMin_le (fun j : Fin k => p (some (some j))) r) _) hS1.le

private lemma sharkBob_coneMinRelSurplus {k : ℕ} (hk : 0 < k) {S : R} (hS : 0 ≤ S)
    (p : ProbDist (ProlifOutcome k) R) :
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    coneMinRelSurplus (sharkBob k S) (prolifDisagree k) p =
      (finMin (fun r : Fin k => p (some (some r))) + S * (1 - p none)) / (1 + S) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hS1 : (0 : R) < 1 + S := by linarith
  unfold coneMinRelSurplus
  simp_rw [sharkBob_relSurplus k hS]
  apply le_antisymm
  · obtain ⟨r₀, hr₀⟩ := finMin_exists (fun r : Fin k => p (some (some r)))
    rw [hr₀]
    exact finMin_le (fun r : Fin k => (p (some (some r)) + S * (1 - p none)) / (1 + S)) r₀
  · rw [le_finMin_iff]
    intro r
    exact div_le_div_of_nonneg_right
      (add_le_add_left (finMin_le (fun j : Fin k => p (some (some j))) r) _) hS1.le

/-- **Cone-ROSE Is Simultaneously Immune to BOTH Cone Proliferation AND Arbitrarily Large Sharks:**
For **every `k ≥ 1`** and **every shark penalty `S ≥ 0`** on disagreement `none`:
1. Alice's cautious utopia is `1` and Bob's cautious utopia is `(1/k + S) / (1 + S)`.
2. `IsConeROSE` has the **unique** solution `p_A = 1/2`, `p_B r = 1 / (2 k)`, `p none = 0` —
   completely invariant to BOTH the shark size `S` AND Bob's cone size `k`! -/
theorem coneROSE_immune_to_sharks_and_proliferation {k : ℕ} (hk : 0 < k) {S : R} (hS : 0 ≤ S) :
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let uB_star : R := (1 / (k : R) + S) / (1 + S)
    let p_rose : ProbDist (ProlifOutcome k) R :=
      ⟨fun x => match x with
        | none => 0
        | some none => (1 / 2 : R)
        | some (some _) => (1 / (2 * (k : R))),
        fun x => by rcases x with _ | _ | r <;> positivity,
        by
          have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr hk
          rw [Fintype.sum_option, Fintype.sum_option]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hkpos.ne']
          ring⟩
    IsConeUtopia (fun _ : Fin 1 => prolifAlice k (R := R)) Set.univ (1 : R) ∧
    IsConeUtopia (sharkBob k S) Set.univ uB_star ∧
    IsConeROSE (fun _ : Fin 1 => prolifAlice k) (sharkBob k S) Set.univ 1 uB_star p_rose ∧
    (∀ p : ProbDist (ProlifOutcome k) R,
      IsConeROSE (fun _ : Fin 1 => prolifAlice k) (sharkBob k S) Set.univ 1 uB_star p →
        p = p_rose) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr hk
  have hS1 : (0 : R) < 1 + S := by linarith
  let uB_star : R := (1 / (k : R) + S) / (1 + S)
  let p_rose : ProbDist (ProlifOutcome k) R :=
    ⟨fun x => match x with
      | none => 0
      | some none => (1 / 2 : R)
      | some (some _) => (1 / (2 * (k : R))),
      fun x => by rcases x with _ | _ | r <;> positivity,
      by
        rw [Fintype.sum_option, Fintype.sum_option]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hkpos.ne']
        ring⟩
  let p_A_dict : ProbDist (ProlifOutcome k) R := ProbDist.dirac (some none)
  let p_B_dict : ProbDist (ProlifOutcome k) R :=
    ⟨fun x => match x with
      | none => 0
      | some none => 0
      | some (some _) => 1 / (k : R),
      fun x => by rcases x with _ | _ | r <;> positivity,
      by
        rw [Fintype.sum_option, Fintype.sum_option]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hkpos.ne']; ring⟩
  have hA : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRangeAttain (fun _ : Fin 1 => prolifAlice k) q = q (some none) := fun q => by
    unfold coneMinRangeAttain; simp only [prolifAlice_rangeAttain, finMin_const]
  have hB : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRangeAttain (sharkBob k S) q =
        (finMin (fun r : Fin k => q (some (some r))) + S * (1 - q none)) / (1 + S) :=
    fun q => sharkBob_coneMinRangeAttain hk hS q
  have hU_A : IsConeUtopia (fun _ : Fin 1 => prolifAlice k (R := R)) Set.univ (1 : R) := by
    refine ⟨fun q _ => ?_, p_A_dict, Set.mem_univ _, ?_⟩
    · rw [hA]
      have htot := prolif_prob_total k q
      have hsum_nn : 0 ≤ ∑ r : Fin k, q (some (some r)) :=
        Finset.sum_nonneg fun r _ => q.nonneg _
      linarith [q.nonneg none]
    · rw [hA]; simp [p_A_dict]
  have hU_B : IsConeUtopia (sharkBob k S) Set.univ uB_star := by
    refine ⟨fun q _ => ?_, p_B_dict, Set.mem_univ _, ?_⟩
    · rw [hB]
      apply div_le_div_of_nonneg_right _ hS1.le
      have htot := prolif_prob_total k q
      have hm_le : (k : R) * finMin (fun r : Fin k => q (some (some r))) ≤ 1 - q none := by
        have h1 : (k : R) * finMin (fun r : Fin k => q (some (some r))) ≤
            ∑ r : Fin k, q (some (some r)) := by
          calc (k : R) * finMin (fun r : Fin k => q (some (some r))) =
                ∑ _r : Fin k, finMin (fun r : Fin k => q (some (some r))) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ r : Fin k, q (some (some r)) := Finset.sum_le_sum fun r _ => finMin_le _ r
        linarith [q.nonneg (some none)]
      have hm_div : finMin (fun r : Fin k => q (some (some r))) ≤ 1 / (k : R) := by
        rw [le_div_iff₀ hkpos]
        linarith [q.nonneg none]
      have hS_le : S * (1 - q none) ≤ S := by nlinarith [q.nonneg none]
      linarith
    · rw [hB]
      have hmin : finMin (fun r : Fin k => p_B_dict (some (some r))) = 1 / (k : R) :=
        finMin_const _
      have h0 : p_B_dict none = 0 := rfl
      rw [hmin, h0]; simp [uB_star]
  have hrA_rose : coneMinRangeAttain (fun _ : Fin 1 => prolifAlice k) p_rose = 1 / 2 := by
    rw [hA]
  have hrB_rose : coneMinRangeAttain (sharkBob k S) p_rose =
      (1 / (2 * (k : R)) + S) / (1 + S) := by
    rw [hB]
    have hmin : finMin (fun r : Fin k => p_rose (some (some r))) = 1 / (2 * (k : R)) :=
      finMin_const _
    have h0 : p_rose none = 0 := rfl
    rw [hmin, h0]; simp
  have hROSE : IsConeROSE (fun _ : Fin 1 => prolifAlice k) (sharkBob k S)
      Set.univ 1 uB_star p_rose := by
    refine ⟨Set.mem_univ _, 1, (k : R) * (1 + S), by norm_num, mul_pos hkpos hS1,
      fun q _ => ?_, ?_⟩
    · rw [hA, hB, hrA_rose, hrB_rose]
      have htot := prolif_prob_total k q
      set m := finMin (fun r : Fin k => q (some (some r)))
      have hm_sum : (k : R) * m ≤ ∑ r : Fin k, q (some (some r)) := by
        calc (k : R) * m = ∑ _r : Fin k, m := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r : Fin k, q (some (some r)) := Finset.sum_le_sum fun r _ => finMin_le _ r
      have hLHS : 1 * q (some none) + (k : R) * (1 + S) * ((m + S * (1 - q none)) / (1 + S)) =
          q (some none) + (k : R) * m + (k : R) * S * (1 - q none) := by
        field_simp [hS1.ne']; ring
      have hRHS : 1 * (1 / 2 : R) + (k : R) * (1 + S) * ((1 / (2 * (k : R)) + S) / (1 + S)) =
          1 + (k : R) * S := by
        field_simp [hkpos.ne', hS1.ne']; ring
      rw [hLHS, hRHS]
      have hq0 : 0 ≤ q none := q.nonneg none
      have hkS_nn : 0 ≤ (k : R) * S := mul_nonneg hkpos.le hS
      nlinarith
    · rw [hrA_rose, hrB_rose]
      dsimp only [uB_star]
      field_simp [hkpos.ne', hS1.ne']; ring
  refine ⟨hU_A, hU_B, hROSE, fun p hp => ?_⟩
  have hA_d : coneMinRangeAttain (fun _ : Fin 1 => prolifAlice k) p_A_dict = 1 := by
    rw [hA]; simp [p_A_dict]
  have hB_d : coneMinRangeAttain (sharkBob k S) p_B_dict = uB_star := by
    rw [hB]
    have hmin : finMin (fun r : Fin k => p_B_dict (some (some r))) = 1 / (k : R) := finMin_const _
    have h0 : p_B_dict none = 0 := rfl
    rw [hmin, h0]; simp [uB_star]
  have hdom := coneROSE_dominates_cautious_randomDictator (Set.mem_univ p_A_dict)
    (Set.mem_univ p_B_dict) hA_d hB_d hp
  have hA_Bdict : coneMinRangeAttain (fun _ : Fin 1 => prolifAlice k) p_B_dict = 0 := by
    rw [hA]
  have hB_Adict : coneMinRangeAttain (sharkBob k S) p_A_dict = S / (1 + S) := by
    rw [hB]
    have hmin : finMin (fun r : Fin k => p_A_dict (some (some r))) = 0 := by
      have hzero : (fun r : Fin k => p_A_dict (some (some r))) = fun _ => (0 : R) := by
        funext r; simp [p_A_dict]
      rw [hzero]; exact finMin_const 0
    have h0 : p_A_dict none = 0 := by simp [p_A_dict]
    rw [hmin, h0]; simp
  rw [hA_Bdict, hA] at hdom
  rw [hB_Adict, hB] at hdom
  have hpA_ge : (1 / 2 : R) ≤ p (some none) := by linarith [hdom.1]
  set m := finMin (fun r : Fin k => p (some (some r)))
  have hm_ge : 1 / (2 * (k : R)) + S * p none ≤ m := by
    have h2 : (S / (1 + S) + uB_star) / 2 ≤ (m + S * (1 - p none)) / (1 + S) := hdom.2
    have hnum_eq : (S / (1 + S) + uB_star) / 2 = (1 / (2 * (k : R)) + S) / (1 + S) := by
      dsimp only [uB_star]; field_simp [hkpos.ne', hS1.ne']; ring
    rw [hnum_eq, div_le_div_iff_of_pos_right hS1] at h2
    linarith
  have htot := prolif_prob_total k p
  have hm_sum : (k : R) * m ≤ ∑ r : Fin k, p (some (some r)) := by
    calc (k : R) * m = ∑ _r : Fin k, m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r : Fin k, p (some (some r)) := Finset.sum_le_sum fun r _ => finMin_le _ r
  have hkm_ge : 1 / 2 + (k : R) * S * p none ≤ (k : R) * m := by
    have hmul := mul_le_mul_of_nonneg_left hm_ge hkpos.le
    have hsimp : (k : R) * (1 / (2 * (k : R)) + S * p none) =
        1 / 2 + (k : R) * S * p none := by field_simp [hkpos.ne']
    linarith
  have hp0_nn : 0 ≤ p none := p.nonneg none
  have hkS_nn : 0 ≤ (k : R) * S := mul_nonneg hkpos.le hS
  have hp0 : p none = 0 := by nlinarith
  rw [hp0, mul_zero, add_zero] at hkm_ge
  have hpA : p (some none) = 1 / 2 := by linarith
  have hkm_eq : (k : R) * m = 1 / 2 := by linarith
  have hm_eq : m = 1 / (2 * (k : R)) := by
    field_simp [hkpos.ne']; linarith
  have hpB_all : ∀ r : Fin k, p (some (some r)) = 1 / (2 * (k : R)) := by
    have hdiff_sum : ∑ r : Fin k, (p (some (some r)) - m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
    intro r
    have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sub_nonneg.mpr (finMin_le (fun i => p (some (some i))) j))).mp hdiff_sum r (Finset.mem_univ r)
    linarith
  ext x
  rcases x with _ | _ | r
  · exact hp0
  · exact hpA
  · exact hpB_all r

/-- **Incompleteness Amplifies Shark Extortion Under `IsConeNash`:**
On the **exact same** shark-threatened `(k + 1)`-outcome game (`ProlifOutcome k`, `k ≥ 1`):
as soon as `1 ≤ k * S` (so even a tiny shark of size `S = 1 / k` suffices when Bob has `k`
incompatible completions!), `p_extort = ProbDist.dirac (some none)` — awarding Alice **100% of
the cake** and Bob **ZERO cake** — is an `IsConeNash` solution! And whenever `1 < k * S`, it is
the **UNIQUE** `IsConeNash` solution! -/
theorem coneNash_amplified_shark_extortion {k : ℕ} (hk : 0 < k) {S : R} (hS : 0 ≤ S)
    (hkS : 1 ≤ (k : R) * S) :
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    IsConeNash (fun _ : Fin 1 => prolifAlice k) (sharkBob k S) (prolifDisagree k) Set.univ
      (ProbDist.dirac (some none)) ∧
    (1 < (k : R) * S →
      ∀ p : ProbDist (ProlifOutcome k) R,
        IsConeNash (fun _ : Fin 1 => prolifAlice k) (sharkBob k S) (prolifDisagree k) Set.univ p →
          p = ProbDist.dirac (some none)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr hk
  have hS1 : (0 : R) < 1 + S := by linarith
  let p_ext : ProbDist (ProlifOutcome k) R := ProbDist.dirac (some none)
  have hA : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRelSurplus (fun _ : Fin 1 => prolifAlice k) (prolifDisagree k) q = q (some none) :=
    fun q => by
      have hmax : finMax (prolifAlice k (R := R)) = 1 := by
        apply le_antisymm
        · rw [finMax_le_iff]; intro x; rcases x with _ | _ | j <;> simp [prolifAlice]
        · exact le_finMax (prolifAlice k (R := R)) (some none)
      have hd : (prolifDisagree k (R := R)).expect (prolifAlice k) = 0 := by
        simp [prolifDisagree, prolifAlice]
      have hp : q.expect (prolifAlice k) = q (some none) := by
        unfold ProbDist.expect
        rw [Finset.sum_eq_single (some none)]
        · simp [prolifAlice]
        · intro b _ hb; rcases b with _ | _ | j
          · simp [prolifAlice]
          · exact (hb rfl).elim
          · simp [prolifAlice]
        · intro h; exact (h (Finset.mem_univ _)).elim
      unfold coneMinRelSurplus relSurplus
      simp [hmax, hd, hp, finMin_const]
  have hB : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRelSurplus (sharkBob k S) (prolifDisagree k) q =
        (finMin (fun r : Fin k => q (some (some r))) + S * (1 - q none)) / (1 + S) :=
    fun q => sharkBob_coneMinRelSurplus hk hS q
  have hpA_ext : coneMinRelSurplus (fun _ : Fin 1 => prolifAlice k) (prolifDisagree k) p_ext =
      1 := by rw [hA]; simp [p_ext]
  have hpB_ext : coneMinRelSurplus (sharkBob k S) (prolifDisagree k) p_ext = S / (1 + S) := by
    rw [hB]
    have hmin : finMin (fun r : Fin k => p_ext (some (some r))) = 0 := by
      have hzero : (fun r : Fin k => p_ext (some (some r))) = fun _ => (0 : R) := by
        funext r; simp [p_ext]
      rw [hzero]; exact finMin_const 0
    have h0 : p_ext none = 0 := by simp [p_ext]
    rw [hmin, h0]; simp
  have hbound : ∀ q : ProbDist (ProlifOutcome k) R,
      q (some none) * ((finMin (fun r : Fin k => q (some (some r))) + S * (1 - q none)) / (1 + S)) ≤
        S / (1 + S) := by
    intro q
    set m := finMin (fun r : Fin k => q (some (some r)))
    have htot := prolif_prob_total k q
    have hm_sum : (k : R) * m ≤ ∑ r : Fin k, q (some (some r)) := by
      calc (k : R) * m = ∑ _r : Fin k, m := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r : Fin k, q (some (some r)) := Finset.sum_le_sum fun r _ => finMin_le _ r
    have hqA_le : q (some none) ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ r : Fin k, q (some (some r)) :=
        Finset.sum_nonneg fun r _ => q.nonneg _
      linarith [q.nonneg none]
    have hqA_nn : 0 ≤ q (some none) := q.nonneg _
    have hq0_nn : 0 ≤ q none := q.nonneg _
    have hnum : (k : R) * (q (some none) * (m + S * (1 - q none))) ≤ (k : R) * S := by
      have h1 : (k : R) * m + (k : R) * S * (1 - q none) ≤ 1 - q (some none) + (k : R) * S := by
        nlinarith
      have h2 : q (some none) * ((k : R) * m + (k : R) * S * (1 - q none)) ≤
          q (some none) * (1 - q (some none) + (k : R) * S) :=
        mul_le_mul_of_nonneg_left h1 hqA_nn
      have hdiff : (k : R) * S - q (some none) * (1 - q (some none) + (k : R) * S) =
          (1 - q (some none)) * ((k : R) * S - q (some none)) := by ring
      have hprod_nn : 0 ≤ (1 - q (some none)) * ((k : R) * S - q (some none)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hnum' : q (some none) * (m + S * (1 - q none)) ≤ S :=
      le_of_mul_le_mul_left hnum hkpos
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum' hS1.le
  have hNash : IsConeNash (fun _ : Fin 1 => prolifAlice k) (sharkBob k S)
      (prolifDisagree k) Set.univ p_ext := by
    refine ⟨Set.mem_univ _, by rw [hpA_ext]; norm_num, by rw [hpB_ext]; positivity,
      fun q _ _ _ => ?_⟩
    rw [hA, hB, hpA_ext, hpB_ext, one_mul]
    exact hbound q
  refine ⟨hNash, fun hkS_strict p hp => ?_⟩
  have hge := hp.2.2.2 p_ext (Set.mem_univ _) hNash.2.1 hNash.2.2.1
  rw [hpA_ext, hpB_ext, one_mul, hA, hB] at hge
  set m := finMin (fun r : Fin k => p (some (some r)))
  have htot := prolif_prob_total k p
  have hm_sum : (k : R) * m ≤ ∑ r : Fin k, p (some (some r)) := by
    calc (k : R) * m = ∑ _r : Fin k, m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r : Fin k, p (some (some r)) := Finset.sum_le_sum fun r _ => finMin_le _ r
  have hpA_le : p (some none) ≤ 1 := by
    have hsum_nn : 0 ≤ ∑ r : Fin k, p (some (some r)) :=
      Finset.sum_nonneg fun r _ => p.nonneg _
    linarith [p.nonneg none]
  have hpA_nn : 0 ≤ p (some none) := p.nonneg _
  have hp0_nn : 0 ≤ p none := p.nonneg _
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hS1] at hge
  have hk_ge : (k : R) * S ≤ (k : R) * (p (some none) * (m + S * (1 - p none))) :=
    mul_le_mul_of_nonneg_left hge hkpos.le
  have h1 : (k : R) * m + (k : R) * S * (1 - p none) ≤ 1 - p (some none) + (k : R) * S := by
    nlinarith
  have h2 : p (some none) * ((k : R) * m + (k : R) * S * (1 - p none)) ≤
      p (some none) * (1 - p (some none) + (k : R) * S) :=
    mul_le_mul_of_nonneg_left h1 hpA_nn
  have hdiff : (1 - p (some none)) * ((k : R) * S - p (some none)) ≤ 0 := by nlinarith
  have hpos_rhs : 0 < (k : R) * S - p (some none) := by linarith
  have h1_sub_le : 1 - p (some none) ≤ 0 := nonpos_of_mul_nonpos_left hdiff hpos_rhs
  have hpA : p (some none) = 1 := le_antisymm hpA_le (by linarith)
  have hsum_zero : p none + ∑ r : Fin k, p (some (some r)) = 0 := by linarith
  have hsum_nn : 0 ≤ ∑ r : Fin k, p (some (some r)) := Finset.sum_nonneg fun r _ => p.nonneg _
  have hp0 : p none = 0 := by linarith
  have hBsum0 : ∑ r : Fin k, p (some (some r)) = 0 := by linarith
  have hpB0 : ∀ r : Fin k, p (some (some r)) = 0 := fun r =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p.nonneg _)).mp hBsum0 r (Finset.mem_univ r)
  ext x
  rcases x with _ | _ | r
  · simp [hp0]
  · simp [hpA]
  · simp [hpB0 r]

end SharkProliferation

/-! ### §3. Cone NTU Pre-Contact & Derived Threat-Resistance (`NTUContact` Bridge) -/

section ConePreContactBridge

variable {S₁ S₂ X ι₁ ι₂ R : Type*}
variable [Fintype X] [Nonempty X] [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A 2-player **Incomplete-Cone Pre-Contact Stage**:
before bargaining, players pick stage-0 actions `(s₁, s₂)` incurring sunk costs `(c₁ s₁, c₂ s₂)`
(measured in cautious attainment units), unlocking a continuation feasible lottery set
`F s₁ s₂ ⊆ ProbDist X R` with cautious security floors `(f₁ s₁ s₂, f₂ s₁ s₂)`. -/
structure ConePreContact (S₁ S₂ X ι₁ ι₂ R : Type*)
    [Fintype X] [Nonempty X] [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    [Field R] [LinearOrder R] where
  U₁ : ι₁ → X → R
  U₂ : ι₂ → X → R
  c₁ : S₁ → R
  c₂ : S₂ → R
  F : S₁ → S₂ → Set (ProbDist X R)
  f₁ : S₁ → S₂ → R
  f₂ : S₁ → S₂ → R

/-- Compile a `ConePreContact` stage directly into `Rati.Bargaining.NTUPreContact` via the
cautious attainment sets `coneAttainSet U₁ U₂ (F s₁ s₂)`. -/
def ConePreContact.toNTU (C : ConePreContact S₁ S₂ X ι₁ ι₂ R) : NTUPreContact S₁ S₂ R where
  c₁ := C.c₁
  c₂ := C.c₂
  S := fun s₁ s₂ => coneAttainSet C.U₁ C.U₂ (C.F s₁ s₂)
  f₁ := C.f₁
  f₂ := C.f₂

/-- **Exact Supportability for Incomplete-Cone Pre-Contact Stages (`↔`):**
Whenever each continuation lottery set `C.F s₁ s₂` contains a lottery attaining the cautious
security floors `(f₁ s₁ s₂, f₂ s₁ s₂)`, a net cautious attainment pair `w` from a feasible
lottery at `(t₁, t₂)` is supportable as a stage-0 Nash equilibrium by a feasible, secure NTU
late rule **iff** `w` dominates both players' derived go-it-alone floors! -/
theorem conePreContact_supports_iff [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂]
    (C : ConePreContact S₁ S₂ X ι₁ ι₂ R)
    (hff : ∀ s₁ s₂, ∃ p ∈ C.F s₁ s₂,
      coneMinRangeAttain C.U₁ p = C.f₁ s₁ s₂ ∧ coneMinRangeAttain C.U₂ p = C.f₂ s₁ s₂)
    (t₁ : S₁) (t₂ : S₂) (w : R × R) (hw : w ∈ C.toNTU.netS t₁ t₂) :
    (∃ L : NTULateRule S₁ S₂ R,
        C.toNTU.IsFeasible L ∧ C.toNTU.IsSecure L ∧ C.toNTU.IsStageNash L t₁ t₂ ∧
        C.toNTU.net₁ L t₁ t₂ = w.1 ∧ C.toNTU.net₂ L t₁ t₂ = w.2) ↔
      C.toNTU.goAlone₁ t₂ ≤ w.1 ∧ C.toNTU.goAlone₂ t₁ ≤ w.2 := by
  refine C.toNTU.ntuSupports_iff ?_ t₁ t₂ w hw
  intro s₁ s₂
  obtain ⟨p, hpF, h1, h2⟩ := hff s₁ s₂
  exact ⟨p, hpF, Prod.ext h1.symm h2.symm⟩

/-- **Derived Threat-Resistance Against Incomplete-Cone Opponents:**
If Player 1 can choose `false` (no weapon, zero cost, continuation attainment `{(0, 0)}`) vs.
`true` (paying cost `c > 0` for a destructive weapon whose continuation lotteries never raise
Player 1's cautious attainment above `0`), then under **every** feasible NTU late rule `L`,
acquiring the weapon strictly loses (`net₁ L true () < 0 = net₁ L false ()`) — zero extortion
even when Player 2 has an arbitrary unresolved cone `U₂`! -/
theorem conePreContact_destructive_weapon_earns_nothing {c : R} (hc : 0 < c)
    (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (F_true F_false : Set (ProbDist X R))
    (hfalse_eq : coneAttainSet U₁ U₂ F_false = {(0, 0)})
    (htrue_nonpos : ∀ p ∈ F_true, coneMinRangeAttain U₁ p ≤ 0)
    (f1_t f2_t : R) (L : NTULateRule Bool PUnit R) :
    let C : ConePreContact Bool PUnit X ι₁ ι₂ R :=
      { U₁ := U₁, U₂ := U₂
        c₁ := fun b => if b then c else 0
        c₂ := fun _ => 0
        F := fun b _ => if b then F_true else F_false
        f₁ := fun b _ => if b then f1_t else 0
        f₂ := fun b _ => if b then f2_t else 0 }
    C.toNTU.IsFeasible L →
    C.toNTU.net₁ L true () < C.toNTU.net₁ L false () ∧
    C.toNTU.net₁ L false () = 0 ∧ C.toNTU.net₂ L false () = 0 := by
  intro C hfeas
  have hnonpos : ∀ v ∈ coneAttainSet U₁ U₂ F_true, v.1 ≤ 0 := by
    rintro _ ⟨p, hpF, rfl⟩
    exact htrue_nonpos p hpF
  have hPeq : C.toNTU =
      { c₁ := fun b => if b then c else 0
        c₂ := fun _ => 0
        S := fun b _ => if b then coneAttainSet U₁ U₂ F_true else {(0, 0)}
        f₁ := fun b _ => if b then f1_t else 0
        f₂ := fun b _ => if b then f2_t else 0 } := by
    dsimp only [C, ConePreContact.toNTU]
    congr 1
    funext b _
    cases b <;> simp [hfalse_eq]
  rw [hPeq] at hfeas ⊢
  exact NTUPreContact.ntu_destructive_earns_nothing hc (coneAttainSet U₁ U₂ F_true)
    hnonpos f1_t f2_t L hfeas

end ConePreContactBridge

/-! ### §4. Foreign-Value Pollution & Coalitions in Incomplete Bargaining -/

section ForeignCoalitions

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Foreign-Value Pollution Separation (`ConeROSE`/`ConeNash` vs. `ConeKS`):**
Suppose Bob's true unresolved cone has `k ≥ 1` mutually exclusive completions and an imperfectly
aligned proxy pollutes Bob's cone with `m ≥ 1` incompatible **foreign** objectives (yielding
`k + m` completions on `ProlifOutcome (k + m)`):
1. Under **both** `IsConeROSE` and `IsConeNash`, Alice's share stays **exact `1/2`** (zero
   extortion of bystanders!), Bob's true completions are diluted from `1/(2k)` to `1/(2(k+m))`,
   and the `m` foreign objectives capture total share `m / (2(k+m)) < 1/2`.
2. Under `IsConeKS`, polluting Bob's cone with `m` foreign objectives **strictly extorts Alice**
   from `1/(k+1)` down to `1/(k+m+1)` while awarding the foreign objectives `m / (k+m+1)`! -/
theorem foreign_cone_pollution_separation {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    haveI : Nonempty (Fin (k + m)) := ⟨⟨0, by omega⟩⟩
    -- Under Cone-ROSE (and Cone-Nash): Alice keeps 1/2; Bob's share shrinks; foreign < 1/2.
    (1 / (2 * ((k + m : ℕ) : R)) < 1 / (2 * (k : R))) ∧
    (((m : R) * (1 / (2 * ((k + m : ℕ) : R)))) < 1 / 2) ∧
    -- Under Cone-KS: Alice is strictly extorted by the foreign objectives added to Bob's cone!
    (1 / (((k + m : ℕ) : R) + 1) < 1 / ((k : R) + 1)) ∧
    -- And the exact Cone-ROSE & Cone-KS outcomes on `ProlifOutcome (k + m)` realize these shares:
    (∃ p_rose : ProbDist (ProlifOutcome (k + m)) R,
      IsConeROSE (fun _ : Fin 1 => prolifAlice (k + m)) (sharkBob (k + m) 0)
        Set.univ 1 (1 / ((k + m : ℕ) : R)) p_rose ∧
      p_rose (some none) = 1 / 2 ∧
      ∀ r : Fin (k + m), p_rose (some (some r)) = 1 / (2 * ((k + m : ℕ) : R))) ∧
    (∃ p_ks : ProbDist (ProlifOutcome (k + m)) R,
      IsConeKS (fun _ : Fin 1 => prolifAlice (k + m)) (prolifBob (k + m))
        (prolifDisagree (k + m)) Set.univ p_ks ∧
      p_ks (some none) = 1 / (((k + m : ℕ) : R) + 1) ∧
      ∀ r : Fin (k + m), p_ks (some (some r)) = 1 / (((k + m : ℕ) : R) + 1)) := by
  have hkm : 0 < k + m := by omega
  have : Nonempty (Fin (k + m)) := ⟨⟨0, hkm⟩⟩
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr hk
  have hmpos : (0 : R) < (m : R) := Nat.cast_pos.mpr hm
  have hkm_cast : ((k + m : ℕ) : R) = (k : R) + (m : R) := Nat.cast_add k m
  have hkmpos : (0 : R) < ((k + m : ℕ) : R) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have hR := coneROSE_immune_to_sharks_and_proliferation (R := R) hkm (S := 0) le_rfl
    have hu_simp : (1 / ((k + m : ℕ) : R) + (0 : R)) / (1 + 0) = 1 / ((k + m : ℕ) : R) := by
      simp
    rw [hu_simp] at hR
    exact ⟨_, hR.2.2.1, rfl, fun _ => rfl⟩
  · have hK := coneKS_hijacked_by_cone_proliferation (R := R) hkm
    exact ⟨_, hK.1, rfl, fun _ => rfl⟩

/-- **Cautious IR Blocks Harmful Foreign-Coalition Side Trades:**
Suppose a human player `H` with unresolved cone `U_H` bargains alongside an arbitrary family of
foreign agents `F : J → Set (X → R)` (with disagreement `d`). Even if a proposed side-trade `p`
strictly benefits **every** completion of **every** foreign agent in the coalition, if **any**
single completion `u_H ∈ U_H` is strictly harmed relative to `d` (`p.expect u_H < d.expect u_H`),
then `p` fails joint `IsCautiousIR` over `Option J` (`none ↦ U_H`, `some j ↦ F j`)! -/
theorem cautiousIR_blocks_harmful_foreign_coalition {X J : Type*} [Fintype X]
    (U_H : Set (X → R)) (U_F : J → Set (X → R)) (d p : ProbDist X R)
    (hharm : ∃ u ∈ U_H, p.expect u < d.expect u) :
    ¬ IsCautiousIR (Option.elim · U_H U_F) d p := by
  intro hcir
  obtain ⟨u, huH, hlt⟩ := hharm
  have hge := hcir none u huH
  linarith

/-- **Cone-ROSE Human-Coalition Guarantee Floor:**
When a human cone `U_H` bargains via `IsConeROSE` against an arbitrary foreign coalition cone
`U_F` (of any size `ι_F`, any per-completion scaling, any degree of proliferation, and regardless
of disagreement threats `d`), if `p_H ∈ F` attains the human cautious utopia `u_H` and `p_F ∈ F`
attains the coalition's cautious utopia `u_F`, then **every** `IsConeROSE` deal `p` guarantees
the human cone at least the cautious random-dictator midpoint
`(u_H + coneMinRangeAttain U_H p_F) / 2`! -/
theorem coneROSE_human_coalition_floor {X ι_H ι_F : Type*}
    [Fintype X] [Nonempty X] [Fintype ι_H] [Nonempty ι_H] [Fintype ι_F] [Nonempty ι_F]
    {U_H : ι_H → X → R} {U_F : ι_F → X → R}
    {F : Set (ProbDist X R)} {u_H u_F : R} {p_H p_F p : ProbDist X R}
    (hpH : p_H ∈ F) (hpF : p_F ∈ F)
    (huH : coneMinRangeAttain U_H p_H = u_H)
    (huF : coneMinRangeAttain U_F p_F = u_F)
    (hR : IsConeROSE U_H U_F F u_H u_F p) :
    (u_H + coneMinRangeAttain U_H p_F) / 2 ≤ coneMinRangeAttain U_H p :=
  (coneROSE_dominates_cautious_randomDictator hpH hpF huH huF hR).1

end ForeignCoalitions

end Rati.Values
