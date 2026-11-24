/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axiomatic 2-Player Bargaining: Nash, Kalai–Smorodinsky, and ROSE Bargaining

This module unifies 2-player axiomatic bargaining solutions over an arbitrary linearly ordered
field `R` (completely `ℝ`-free — zero calculus, zero Hahn–Banach):

1. **§1 Nash Bargaining Solution & Virtual-Currency Bridge (Diffractor Posts 1 & 2)**:
   * `BargainingProblem R`, `IsConvex2D`, `IsParetoOptimal`, `IsIndividuallyRational`,
     `IsNashSolution`.
   * Nash axioms proved purely algebraically: `nashSolution_pareto`,
     `nashSolution_affine_invariance`, `nashSolution_symmetry`, `nashSolution_iia`, and
     `nashSolution_unique`.
   * **Post 2 Virtual-Currency Bridge (`isNashSolution_iff_virtualPriceSplit`)**:
     On any convex feasible set, a strictly individually rational point `p` is the Nash
     bargaining solution iff there exist positive virtual prices `a₁, a₂ > 0` such that
     `p` maximizes `a₁ x + a₂ y` and `a₁ (p.1 - d.1) = a₂ (p.2 - d.2)` (equal virtual distance
     *up from disagreement `d`*).
2. **§2 Kalai–Smorodinsky Bargaining Solution (Post 1)**:
   * `IsKalaiSmorodinsky`, `kalaiSmorodinsky_affine_invariance`, `kalaiSmorodinsky_symmetry`,
     `kalaiSmorodinsky_monotonicity`.
   * Concrete `ℚ`-witness `nash_ne_kalaiSmorodinsky` separating Nash from Kalai–Smorodinsky.
   * Transferable-utility coincidence (`tuBargaining_nash_ks_eq`) and Pedro & Pierre's
     `burrito_bargaining` (`$8`).
3. **§3 ROSE Bargaining, Disagreement-Point Invariance, & Random-Dictator Dominance (Post 4)**:
   * `IsUtopiaPoint`, `isUtopiaPoint_unique`, and `IsROSEBargainingPoint` (dual virtual-currency
     condition `a₁ (u.1 - p.1) = a₂ (u.2 - p.2)` — equal virtual distance *down from utopia `u`*).
   * `roseBargaining_affine_invariance`, `roseBargaining_disagreement_invariance` ("oh no sharks"),
     `roseBargaining_dominates_randomDictator`, `nash_not_dominating_randomDictator` (concrete `ℚ`
     triangle witness), and `roseBargaining_tu_widget` (`$9`).
-/

namespace Rati.Bargaining

section AxiomaticBargaining

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### §1 Nash Bargaining Solution & Virtual-Currency Bridge -/

/-- A 2-player bargaining problem consists of a feasible utility set `S ⊆ R × R`
and a disagreement point `d ∈ R × R`. -/
structure BargainingProblem (R : Type*) where
  S : Set (R × R)
  d : R × R

/-- Convexity of a subset of `R × R` over an ordered field `R` (no `ℝ`-module needed). -/
def IsConvex2D (S : Set (R × R)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ t : R, 0 ≤ t → t ≤ 1 →
    ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) ∈ S

/-- Strong Pareto optimality of a feasible point `p ∈ S`. -/
def IsParetoOptimal (S : Set (R × R)) (p : R × R) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, p.1 ≤ q.1 → p.2 ≤ q.2 → q = p

/-- Individual rationality: both players get at least their disagreement payoff. -/
def IsIndividuallyRational (d p : R × R) : Prop :=
  d.1 ≤ p.1 ∧ d.2 ≤ p.2

/-- **Nash Bargaining Solution**: a feasible individually rational point maximizing
the Nash product `(x - d₁)(y - d₂)` over all individually rational feasible points. -/
def IsNashSolution (P : BargainingProblem R) (p : R × R) : Prop :=
  p ∈ P.S ∧ IsIndividuallyRational P.d p ∧
    ∀ q ∈ P.S, IsIndividuallyRational P.d q →
      (q.1 - P.d.1) * (q.2 - P.d.2) ≤ (p.1 - P.d.1) * (p.2 - P.d.2)

/-- Positive affine transformation of a utility pair `(x, y) ↦ (a₁ x + b₁, a₂ y + b₂)`. -/
def affineMap (a₁ b₁ a₂ b₂ : R) (p : R × R) : R × R :=
  (a₁ * p.1 + b₁, a₂ * p.2 + b₂)

/-- Positive affine rescaling of a bargaining problem. -/
def BargainingProblem.mapAffine (P : BargainingProblem R) (a₁ b₁ a₂ b₂ : R) :
    BargainingProblem R where
  S := affineMap a₁ b₁ a₂ b₂ '' P.S
  d := affineMap a₁ b₁ a₂ b₂ P.d

/-- **Axiom 1 — Pareto Optimality of Nash**: Any strictly individually rational Nash
bargaining solution is strongly Pareto optimal. -/
theorem nashSolution_pareto {P : BargainingProblem R} {p : R × R}
    (hN : IsNashSolution P p) (h1 : P.d.1 < p.1) (h2 : P.d.2 < p.2) :
    IsParetoOptimal P.S p := by
  refine ⟨hN.1, fun q hq hq1 hq2 => ?_⟩
  have hqIR : IsIndividuallyRational P.d q := ⟨le_trans hN.2.1.1 hq1, le_trans hN.2.1.2 hq2⟩
  have hprod := hN.2.2 q hq hqIR
  have hp1 : 0 < p.1 - P.d.1 := sub_pos.mpr h1
  have hp2 : 0 < p.2 - P.d.2 := sub_pos.mpr h2
  have hdx : 0 ≤ q.1 - p.1 := sub_nonneg.mpr hq1
  have hdy : 0 ≤ q.2 - p.2 := sub_nonneg.mpr hq2
  have hexp : (q.1 - P.d.1) * (q.2 - P.d.2) - (p.1 - P.d.1) * (p.2 - P.d.2) =
      (q.1 - p.1) * (p.2 - P.d.2) + (p.1 - P.d.1) * (q.2 - p.2) +
      (q.1 - p.1) * (q.2 - p.2) := by ring
  have hle : (q.1 - p.1) * (p.2 - P.d.2) + (p.1 - P.d.1) * (q.2 - p.2) +
      (q.1 - p.1) * (q.2 - p.2) ≤ 0 := by linarith
  have h1_nonneg : 0 ≤ (q.1 - p.1) * (p.2 - P.d.2) := mul_nonneg hdx hp2.le
  have h2_nonneg : 0 ≤ (p.1 - P.d.1) * (q.2 - p.2) := mul_nonneg hp1.le hdy
  have h3_nonneg : 0 ≤ (q.1 - p.1) * (q.2 - p.2) := mul_nonneg hdx hdy
  have h1_zero : (q.1 - p.1) * (p.2 - P.d.2) = 0 := by linarith
  have h2_zero : (p.1 - P.d.1) * (q.2 - p.2) = 0 := by linarith
  have hx : q.1 = p.1 := sub_eq_zero.mp ((mul_eq_zero.mp h1_zero).resolve_right hp2.ne')
  have hy : q.2 = p.2 := sub_eq_zero.mp ((mul_eq_zero.mp h2_zero).resolve_left hp1.ne')
  exact Prod.ext hx hy

/-- **Axiom 2 — Scale-and-Shift (Affine) Invariance of Nash**: Rescaling utility functions
by positive affine maps `(a₁ x + b₁, a₂ y + b₂)` (`a₁, a₂ > 0`) preserves Nash solutions. -/
theorem nashSolution_affine_invariance {P : BargainingProblem R} {p : R × R}
    {a₁ b₁ a₂ b₂ : R} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsNashSolution (P.mapAffine a₁ b₁ a₂ b₂) (affineMap a₁ b₁ a₂ b₂ p) ↔
      IsNashSolution P p := by
  have ha₁₂ : 0 < a₁ * a₂ := mul_pos ha₁ ha₂
  constructor
  · rintro ⟨⟨p', hp', hp'_eq⟩, ⟨hir1, hir2⟩, hmax⟩
    have hpeq : p' = p := by
      have h1 : a₁ * p'.1 + b₁ = a₁ * p.1 + b₁ := congrArg Prod.fst hp'_eq
      have h2 : a₂ * p'.2 + b₂ = a₂ * p.2 + b₂ := congrArg Prod.snd hp'_eq
      exact Prod.ext (mul_left_cancel₀ ha₁.ne' (by linarith))
        (mul_left_cancel₀ ha₂.ne' (by linarith))
    subst hpeq
    refine ⟨hp', ⟨?_, ?_⟩, fun q hq hqIR => ?_⟩
    · simp only [BargainingProblem.mapAffine, affineMap] at hir1
      exact le_of_mul_le_mul_left (by linarith : a₁ * P.d.1 ≤ a₁ * p'.1) ha₁
    · simp only [BargainingProblem.mapAffine, affineMap] at hir2
      exact le_of_mul_le_mul_left (by linarith : a₂ * P.d.2 ≤ a₂ * p'.2) ha₂
    · have hq' : affineMap a₁ b₁ a₂ b₂ q ∈ (P.mapAffine a₁ b₁ a₂ b₂).S := ⟨q, hq, rfl⟩
      have hq'IR : IsIndividuallyRational (P.mapAffine a₁ b₁ a₂ b₂).d
          (affineMap a₁ b₁ a₂ b₂ q) := by
        simp only [IsIndividuallyRational, BargainingProblem.mapAffine, affineMap]
        exact ⟨by nlinarith [hqIR.1], by nlinarith [hqIR.2]⟩
      have h := hmax _ hq' hq'IR
      simp only [BargainingProblem.mapAffine, affineMap] at h
      have hfactor : (a₁ * a₂) * ((q.1 - P.d.1) * (q.2 - P.d.2)) ≤
          (a₁ * a₂) * ((p'.1 - P.d.1) * (p'.2 - P.d.2)) := by linarith
      exact le_of_mul_le_mul_left hfactor ha₁₂
  · rintro ⟨hpS, ⟨hir1, hir2⟩, hmax⟩
    refine ⟨⟨p, hpS, rfl⟩, ?_, ?_⟩
    · simp only [IsIndividuallyRational, BargainingProblem.mapAffine, affineMap]
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro _ ⟨q, hqS, rfl⟩ ⟨hq1, hq2⟩
      simp only [BargainingProblem.mapAffine, affineMap] at hq1 hq2 ⊢
      have hqIR : IsIndividuallyRational P.d q :=
        ⟨le_of_mul_le_mul_left (by linarith : a₁ * P.d.1 ≤ a₁ * q.1) ha₁,
         le_of_mul_le_mul_left (by linarith : a₂ * P.d.2 ≤ a₂ * q.2) ha₂⟩
      have h := hmax q hqS hqIR
      have hmul := mul_le_mul_of_nonneg_left h ha₁₂.le
      linarith

/-- **Axiom 3 — Symmetry of Nash**: On a convex symmetric bargaining problem with
`d.1 = d.2`, every Nash solution satisfies `p.1 = p.2`. -/
theorem nashSolution_symmetry {P : BargainingProblem R} {p : R × R}
    (hconv : IsConvex2D P.S)
    (hsym : ∀ q, q ∈ P.S → (q.2, q.1) ∈ P.S)
    (hd : P.d.1 = P.d.2)
    (hN : IsNashSolution P p) :
    p.1 = p.2 := by
  have hswap : (p.2, p.1) ∈ P.S := hsym p hN.1
  have hhalf_pos : (0 : R) ≤ (1 : R) / 2 := by positivity
  have hhalf_le : (1 : R) / 2 ≤ 1 := by linarith
  have hmid_mem : ((1 - (1 : R) / 2) * p.1 + (1 / 2) * p.2,
      (1 - (1 : R) / 2) * p.2 + (1 / 2) * p.1) ∈ P.S :=
    hconv p hN.1 (p.2, p.1) hswap (1 / 2) hhalf_pos hhalf_le
  set m := (p.1 + p.2) / 2
  have hm_eq : ((1 - (1 : R) / 2) * p.1 + (1 / 2) * p.2,
      (1 - (1 : R) / 2) * p.2 + (1 / 2) * p.1) = (m, m) := by
    ext <;> dsimp [m] <;> ring
  rw [hm_eq] at hmid_mem
  have hmIR : IsIndividuallyRational P.d (m, m) := by
    refine ⟨?_, ?_⟩ <;> dsimp [m] <;> linarith [hN.2.1.1, hN.2.1.2, hd]
  have hle := hN.2.2 (m, m) hmid_mem hmIR
  have hsq : (m - P.d.1) * (m - P.d.2) - (p.1 - P.d.1) * (p.2 - P.d.2) =
      ((p.1 - p.2) / 2) ^ 2 := by
    dsimp [m]; rw [hd]; ring
  have hsq_le : ((p.1 - p.2) / 2) ^ 2 ≤ 0 := by linarith
  have hsq_zero : ((p.1 - p.2) / 2) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
  have hdiv_zero : (p.1 - p.2) / 2 = 0 := sq_eq_zero_iff.mp hsq_zero
  have hsub_zero : p.1 - p.2 = 0 := by
    have := congrArg (· * 2) hdiv_zero
    rw [div_mul_cancel₀ _ (by norm_num), zero_mul] at this
    exact this
  exact sub_eq_zero.mp hsub_zero

omit [IsStrictOrderedRing R] in
/-- **Axiom 4 — Independence of Irrelevant Alternatives (IIA)**: Shrinking the feasible set
while keeping the Nash solution `p` feasible leaves `p` as a Nash solution. -/
theorem nashSolution_iia {P P' : BargainingProblem R} {p : R × R}
    (hsub : P'.S ⊆ P.S) (hd : P'.d = P.d) (hp : p ∈ P'.S) (hN : IsNashSolution P p) :
    IsNashSolution P' p := by
  refine ⟨hp, hd ▸ hN.2.1, fun q hq hqIR => ?_⟩
  rw [hd] at hqIR ⊢
  exact hN.2.2 q (hsub hq) hqIR

/-- **Uniqueness of Nash Solution** on any convex feasible set whenever strictly positive
surplus is attainable. -/
theorem nashSolution_unique {P : BargainingProblem R} {p q : R × R}
    (hconv : IsConvex2D P.S)
    (hp : IsNashSolution P p) (hq : IsNashSolution P q)
    (hpos : 0 < (p.1 - P.d.1) * (p.2 - P.d.2)) :
    p = q := by
  have hprod_eq : (p.1 - P.d.1) * (p.2 - P.d.2) = (q.1 - P.d.1) * (q.2 - P.d.2) :=
    le_antisymm (hq.2.2 p hp.1 hp.2.1) (hp.2.2 q hq.1 hq.2.1)
  have hmid_mem : ((1 - (1 : R) / 2) * p.1 + (1 / 2) * q.1,
      (1 - (1 : R) / 2) * p.2 + (1 / 2) * q.2) ∈ P.S :=
    hconv p hp.1 q hq.1 (1 / 2) (by positivity) (by linarith)
  set m : R × R := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  have hm_eq : ((1 - (1 : R) / 2) * p.1 + (1 / 2) * q.1,
      (1 - (1 : R) / 2) * p.2 + (1 / 2) * q.2) = m := by
    ext <;> dsimp [m] <;> ring
  rw [hm_eq] at hmid_mem
  have hmIR : IsIndividuallyRational P.d m :=
    ⟨by dsimp [m]; linarith [hp.2.1.1, hq.2.1.1],
     by dsimp [m]; linarith [hp.2.1.2, hq.2.1.2]⟩
  have hle := hp.2.2 m hmid_mem hmIR
  set x₁ := p.1 - P.d.1
  set y₁ := p.2 - P.d.2
  set x₂ := q.1 - P.d.1
  set y₂ := q.2 - P.d.2
  have hx₁ : 0 < x₁ := by
    have h1 : 0 ≤ x₁ := sub_nonneg.mpr hp.2.1.1
    have h2 : 0 ≤ y₁ := sub_nonneg.mpr hp.2.1.2
    rcases eq_or_lt_of_le h1 with h | h
    · exfalso; rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
    · exact h
  have hy₁ : 0 < y₁ := by
    have h2 : 0 ≤ y₁ := sub_nonneg.mpr hp.2.1.2
    rcases eq_or_lt_of_le h2 with h | h
    · exfalso; rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
    · exact h
  have hy₂ : 0 < y₂ := by
    have h2 : 0 ≤ y₂ := sub_nonneg.mpr hq.2.1.2
    rcases eq_or_lt_of_le h2 with h | h
    · exfalso; rw [← h, mul_zero] at hprod_eq; linarith
    · exact h
  have hid : (4 * x₁) * ((m.1 - P.d.1) * (m.2 - P.d.2) - x₁ * y₁) = (x₁ - x₂) ^ 2 * y₂ := by
    have h1 : (4 * x₁) * ((m.1 - P.d.1) * (m.2 - P.d.2) - x₁ * y₁) =
        x₁ * (x₁ * y₂ + x₂ * y₁ - 3 * (x₁ * y₁) + x₂ * y₂) := by
      dsimp [m, x₁, y₁, x₂, y₂]; ring
    rw [h1, ← hprod_eq]
    have h2 : (x₁ - x₂) ^ 2 * y₂ = x₁ ^ 2 * y₂ - 2 * x₁ * (x₂ * y₂) + x₂ * (x₂ * y₂) := by ring
    rw [h2, ← hprod_eq]
    ring
  have hnonpos : (x₁ - x₂) ^ 2 * y₂ ≤ 0 := by
    rw [← hid]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hle)
  have hsq_zero : (x₁ - x₂) ^ 2 = 0 := by
    have hle0 : (x₁ - x₂) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hnonpos hy₂
    exact le_antisymm hle0 (sq_nonneg _)
  have hx_eq : x₁ = x₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hy_eq : y₁ = y₂ := by
    have : x₁ * y₁ = x₁ * y₂ := by rw [← hx_eq] at hprod_eq; exact hprod_eq
    exact mul_left_cancel₀ hx₁.ne' this
  exact Prod.ext (by dsimp [x₁, x₂] at hx_eq; linarith)
    (by dsimp [y₁, y₂] at hy_eq; linarith)

/-- **Post 2 Virtual-Currency Bridge (`isNashSolution_iff_virtualPriceSplit`)**:
On any convex feasible set `P.S`, a strictly individually rational point `p ∈ P.S` is the
Nash bargaining solution **if and only if** there exist positive virtual prices `a₁, a₂ > 0`
such that:
1. `p` maximizes the virtual-currency social welfare `a₁ x + a₂ y` over `P.S` (tangent
   supporting hyperplane), and
2. `a₁ (p.1 - d.1) = a₂ (p.2 - d.2)` (equal virtual-currency surplus split — the exact
   2-player Harsanyi / CoCo equilibrium condition!).

Proved completely algebraically over any ordered field `R` (zero calculus, zero Hahn–Banach!). -/
theorem isNashSolution_iff_virtualPriceSplit {P : BargainingProblem R} {p : R × R}
    (hconv : IsConvex2D P.S) (hpS : p ∈ P.S) (h1 : P.d.1 < p.1) (h2 : P.d.2 < p.2) :
    IsNashSolution P p ↔
      ∃ a₁ a₂ : R, 0 < a₁ ∧ 0 < a₂ ∧
        (∀ q ∈ P.S, a₁ * q.1 + a₂ * q.2 ≤ a₁ * p.1 + a₂ * p.2) ∧
        a₁ * (p.1 - P.d.1) = a₂ * (p.2 - P.d.2) := by
  set x₀ := p.1 - P.d.1
  set y₀ := p.2 - P.d.2
  have hx₀ : 0 < x₀ := sub_pos.mpr h1
  have hy₀ : 0 < y₀ := sub_pos.mpr h2
  constructor
  · intro hN
    refine ⟨y₀, x₀, hy₀, hx₀, ?_, by ring⟩
    intro q hqS
    by_contra hlt
    push Not at hlt
    set dx := q.1 - p.1
    set dy := q.2 - p.2
    set Δ := y₀ * dx + x₀ * dy
    have hΔ : 0 < Δ := by dsimp [Δ, dx, dy]; linarith
    set B : R := 1 + |dx| / x₀ + |dy| / y₀ + |dx * dy| / Δ
    have hB_pos : 0 < B := by
      have hB1 : 0 ≤ |dx| / x₀ := div_nonneg (abs_nonneg _) hx₀.le
      have hB2 : 0 ≤ |dy| / y₀ := div_nonneg (abs_nonneg _) hy₀.le
      have hB3 : 0 ≤ |dx * dy| / Δ := div_nonneg (abs_nonneg _) hΔ.le
      dsimp [B]; linarith
    set t : R := 1 / (2 * B)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_le1 : t ≤ 1 := by
      have h2B : (1 : R) ≤ 2 * B := by
        have hB1 : 0 ≤ |dx| / x₀ := div_nonneg (abs_nonneg _) hx₀.le
        have hB2 : 0 ≤ |dy| / y₀ := div_nonneg (abs_nonneg _) hy₀.le
        have hB3 : 0 ≤ |dx * dy| / Δ := div_nonneg (abs_nonneg _) hΔ.le
        dsimp [B]; linarith
      dsimp [t]
      exact (div_le_one (by positivity)).mpr h2B
    have hr_mem : ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) ∈ P.S :=
      hconv p hpS q hqS t ht_pos.le ht_le1
    have htdx : t * |dx| ≤ x₀ / 2 := by
      have hB_ge : |dx| / x₀ ≤ B := by
        have hB2 : 0 ≤ |dy| / y₀ := div_nonneg (abs_nonneg _) hy₀.le
        have hB3 : 0 ≤ |dx * dy| / Δ := div_nonneg (abs_nonneg _) hΔ.le
        dsimp [B]; linarith
      have h1' : |dx| ≤ B * x₀ := (div_le_iff₀ hx₀).mp hB_ge
      dsimp [t]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htdy : t * |dy| ≤ y₀ / 2 := by
      have hB_ge : |dy| / y₀ ≤ B := by
        have hB1 : 0 ≤ |dx| / x₀ := div_nonneg (abs_nonneg _) hx₀.le
        have hB3 : 0 ≤ |dx * dy| / Δ := div_nonneg (abs_nonneg _) hΔ.le
        dsimp [B]; linarith
      have h1' : |dy| ≤ B * y₀ := (div_le_iff₀ hy₀).mp hB_ge
      dsimp [t]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htdxdy : t * |dx * dy| ≤ Δ / 2 := by
      have hB_ge : |dx * dy| / Δ ≤ B := by
        have hB1 : 0 ≤ |dx| / x₀ := div_nonneg (abs_nonneg _) hx₀.le
        have hB2 : 0 ≤ |dy| / y₀ := div_nonneg (abs_nonneg _) hy₀.le
        dsimp [B]; linarith
      have h1' : |dx * dy| ≤ B * Δ := (div_le_iff₀ hΔ).mp hB_ge
      dsimp [t]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hrIR : IsIndividuallyRational P.d
        ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) := by
      refine ⟨?_, ?_⟩
      · have hneg : -|dx| ≤ dx := neg_abs_le dx
        have hmul : t * (-|dx|) ≤ t * dx := mul_le_mul_of_nonneg_left hneg ht_pos.le
        dsimp [x₀, dx] at htdx hmul ⊢; linarith
      · have hneg : -|dy| ≤ dy := neg_abs_le dy
        have hmul : t * (-|dy|) ≤ t * dy := mul_le_mul_of_nonneg_left hneg ht_pos.le
        dsimp [y₀, dy] at htdy hmul ⊢; linarith
    have hNash_le := hN.2.2 _ hr_mem hrIR
    have hdiff : (((1 - t) * p.1 + t * q.1) - P.d.1) * (((1 - t) * p.2 + t * q.2) - P.d.2) -
        x₀ * y₀ = t * (Δ + t * (dx * dy)) := by
      dsimp [x₀, y₀, dx, dy, Δ]; ring
    have hneg_prod : -|dx * dy| ≤ dx * dy := neg_abs_le _
    have hmul_prod : t * (-|dx * dy|) ≤ t * (dx * dy) :=
      mul_le_mul_of_nonneg_left hneg_prod ht_pos.le
    have hpos_inner : 0 < Δ + t * (dx * dy) := by linarith
    have hstrict : 0 < t * (Δ + t * (dx * dy)) := mul_pos ht_pos hpos_inner
    dsimp [x₀, y₀] at hdiff
    linarith
  · rintro ⟨a₁, a₂, ha₁, ha₂, hsup, hsplit⟩
    refine ⟨hpS, ⟨h1.le, h2.le⟩, fun q hqS hqIR => ?_⟩
    have ha₁₂ : 0 < a₁ * a₂ := mul_pos ha₁ ha₂
    set u₁ := a₁ * (q.1 - P.d.1)
    set u₂ := a₂ * (q.2 - P.d.2)
    set v₁ := a₁ * (p.1 - P.d.1)
    set v₂ := a₂ * (p.2 - P.d.2)
    have hsum_le : u₁ + u₂ ≤ v₁ + v₂ := by
      have h := hsup q hqS
      dsimp [u₁, u₂, v₁, v₂]; linarith
    have hu_nonneg : 0 ≤ u₁ + u₂ := by
      dsimp [u₁, u₂]
      exact add_nonneg (mul_nonneg ha₁.le (sub_nonneg.mpr hqIR.1))
        (mul_nonneg ha₂.le (sub_nonneg.mpr hqIR.2))
    have hv_nonneg : 0 ≤ v₁ + v₂ := le_trans hu_nonneg hsum_le
    have hamgm : 4 * (u₁ * u₂) ≤ (u₁ + u₂) ^ 2 := by nlinarith [sq_nonneg (u₁ - u₂)]
    have hsq_le : (u₁ + u₂) ^ 2 ≤ (v₁ + v₂) ^ 2 := by nlinarith
    have hveq : (v₁ + v₂) ^ 2 = 4 * (v₁ * v₂) := by
      have hv : v₁ = v₂ := hsplit
      rw [hv]; ring
    have h4 : 4 * (a₁ * a₂) * ((q.1 - P.d.1) * (q.2 - P.d.2)) ≤
        4 * (a₁ * a₂) * ((p.1 - P.d.1) * (p.2 - P.d.2)) := by
      dsimp [u₁, u₂, v₁, v₂] at hamgm hsq_le hveq
      linarith
    exact le_of_mul_le_mul_left h4 (by positivity)

/-! ### §2 Kalai–Smorodinsky Bargaining Solution -/

/-- **Kalai–Smorodinsky Bargaining Solution**: given utopia point `u` (`u.1 > d.1`, `u.2 > d.2`),
`p ∈ P.S` lies on the ray from `d` to `u` at the maximal feasible step `t ≥ 0`. -/
def IsKalaiSmorodinsky (P : BargainingProblem R) (u p : R × R) : Prop :=
  p ∈ P.S ∧
    ∃ t : R, 0 ≤ t ∧
      p = (P.d.1 + t * (u.1 - P.d.1), P.d.2 + t * (u.2 - P.d.2)) ∧
      ∀ t' : R, (P.d.1 + t' * (u.1 - P.d.1), P.d.2 + t' * (u.2 - P.d.2)) ∈ P.S → t' ≤ t

/-- Kalai–Smorodinsky is invariant under positive affine transformations. -/
theorem kalaiSmorodinsky_affine_invariance {P : BargainingProblem R} {u p : R × R}
    {a₁ b₁ a₂ b₂ : R} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsKalaiSmorodinsky (P.mapAffine a₁ b₁ a₂ b₂)
      (affineMap a₁ b₁ a₂ b₂ u) (affineMap a₁ b₁ a₂ b₂ p) ↔
      IsKalaiSmorodinsky P u p := by
  have hinj : Function.Injective (affineMap a₁ b₁ a₂ b₂) := by
    intro x y h
    have h1 : a₁ * x.1 + b₁ = a₁ * y.1 + b₁ := congrArg Prod.fst h
    have h2 : a₂ * x.2 + b₂ = a₂ * y.2 + b₂ := congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ ha₁.ne' (by linarith))
      (mul_left_cancel₀ ha₂.ne' (by linarith))
  have hray : ∀ t : R,
      ((P.mapAffine a₁ b₁ a₂ b₂).d.1 + t * ((affineMap a₁ b₁ a₂ b₂ u).1 -
        (P.mapAffine a₁ b₁ a₂ b₂).d.1),
       (P.mapAffine a₁ b₁ a₂ b₂).d.2 + t * ((affineMap a₁ b₁ a₂ b₂ u).2 -
        (P.mapAffine a₁ b₁ a₂ b₂).d.2)) =
      affineMap a₁ b₁ a₂ b₂ (P.d.1 + t * (u.1 - P.d.1), P.d.2 + t * (u.2 - P.d.2)) := by
    intro t; ext <;> simp [BargainingProblem.mapAffine, affineMap] <;> ring
  constructor
  · rintro ⟨⟨p', hp', hp'_eq⟩, t, ht0, hpeq, hmax⟩
    have := hinj hp'_eq; subst this
    refine ⟨hp', t, ht0, ?_, fun t' ht' => ?_⟩
    · rw [hray] at hpeq; exact hinj hpeq
    · apply hmax t'
      rw [hray]
      exact ⟨_, ht', rfl⟩
  · rintro ⟨hpS, t, ht0, hpeq, hmax⟩
    refine ⟨⟨p, hpS, rfl⟩, t, ht0, ?_, fun t' ht' => ?_⟩
    · rw [hray, ← hpeq]
    · rw [hray] at ht'
      rcases ht' with ⟨q, hqS, hqeq⟩
      rw [hinj hqeq] at hqS
      exact hmax t' hqS

omit [IsStrictOrderedRing R] in
/-- Kalai–Smorodinsky is symmetric when `d.1 = d.2` and `u.1 = u.2`. -/
theorem kalaiSmorodinsky_symmetry {P : BargainingProblem R} {u p : R × R}
    (hd : P.d.1 = P.d.2) (hu : u.1 = u.2) (hKS : IsKalaiSmorodinsky P u p) :
    p.1 = p.2 := by
  rcases hKS with ⟨_, t, _, rfl, _⟩
  simp [hd, hu]

/-- **Monotonicity of Kalai–Smorodinsky**: If the feasible set expands while keeping the
disagreement point `d` and utopia point `u` fixed (`u > d`), both players weakly gain! -/
theorem kalaiSmorodinsky_monotonicity {P P' : BargainingProblem R} {u p p' : R × R}
    (hsub : P.S ⊆ P'.S) (hd : P'.d = P.d)
    (hu1 : P.d.1 ≤ u.1) (hu2 : P.d.2 ≤ u.2)
    (hKS : IsKalaiSmorodinsky P u p) (hKS' : IsKalaiSmorodinsky P' u p') :
    p.1 ≤ p'.1 ∧ p.2 ≤ p'.2 := by
  rcases hKS with ⟨hpS, t, _, rfl, _⟩
  rcases hKS' with ⟨_, t', _, rfl, hmax'⟩
  have hmem' : (P'.d.1 + t * (u.1 - P'.d.1), P'.d.2 + t * (u.2 - P'.d.2)) ∈ P'.S := by
    rw [hd]; exact hsub hpS
  have htt' : t ≤ t' := hmax' t hmem'
  rw [hd]
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Nash ≠ Kalai–Smorodinsky (Concrete `ℚ` Counterexample, Post 1)**:
On the triangle `S = { (x, y) | x ≥ 0, y ≥ 0, 2 x + y ≤ 2, y ≤ 1 }` with `d = (0, 0)` and
utopia point `u = (1, 1)`:
- The **Nash** bargaining solution is `(1/2, 1)` (maximizing `x * y` with value `1/2`),
- The **Kalai–Smorodinsky** solution is `(2/3, 2/3)` (where `x = y` hits `2 x + y = 2`)! -/
theorem nash_ne_kalaiSmorodinsky :
    let P : BargainingProblem ℚ :=
      { S := { q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 2 * q.1 + q.2 ≤ 2 ∧ q.2 ≤ 1 }, d := (0, 0) }
    IsNashSolution P (1 / 2, 1) ∧
    IsKalaiSmorodinsky P (1, 1) (2 / 3, 2 / 3) ∧
    ((1 / 2 : ℚ), (1 : ℚ)) ≠ (2 / 3, 2 / 3) := by
  refine ⟨?_, ?_, by norm_num⟩
  · refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun q hq _ => ?_⟩
    rcases hq with ⟨hq1, hq2, hline, hy1⟩
    simp only [sub_zero]
    nlinarith [sq_nonneg (1 - q.2)]
  · refine ⟨by norm_num, 2 / 3, by norm_num, by norm_num, fun t' ht' => ?_⟩
    rcases ht' with ⟨_, _, hline, _⟩
    linarith

/-- **Transferable-Utility Bargaining (Post 1)**: On the linear frontier
`S = { (x, y) | x + y ≤ M }` with `d.1 + d.2 ≤ M`, Nash, Kalai–Smorodinsky, and CoCo all
agree at the exact 50/50 surplus split `((M + d.1 - d.2) / 2, (M + d.2 - d.1) / 2)`! -/
theorem tuBargaining_nash_ks_eq (M : R) (d : R × R) (hM : d.1 + d.2 ≤ M) :
    let P : BargainingProblem R := { S := { q | q.1 + q.2 ≤ M }, d := d }
    let p : R × R := ((M + d.1 - d.2) / 2, (M + d.2 - d.1) / 2)
    let u : R × R := (M - d.2, M - d.1)
    IsNashSolution P p ∧ (d.1 + d.2 < M → IsKalaiSmorodinsky P u p) := by
  intro P p u
  constructor
  · refine ⟨by dsimp [P, p]; linarith, ⟨by dsimp [P, p]; linarith, by dsimp [P, p]; linarith⟩, ?_⟩
    intro q hq hqIR
    have hq' : q.1 + q.2 ≤ M := hq
    dsimp [P, p]
    have hsum : (q.1 - d.1) + (q.2 - d.2) ≤ M - d.1 - d.2 := by linarith
    have hnonneg : 0 ≤ (q.1 - d.1) + (q.2 - d.2) := by linarith [hqIR.1, hqIR.2]
    nlinarith [sq_nonneg ((q.1 - d.1) - (q.2 - d.2))]
  · intro hlt
    refine ⟨by dsimp [P, p]; linarith, 1 / 2, by positivity, ?_, fun t' ht' => ?_⟩
    · ext <;> dsimp [P, p, u] <;> ring
    · have h : (d.1 + t' * (M - d.2 - d.1)) + (d.2 + t' * (M - d.1 - d.2)) ≤ M := ht'
      have hsurp : 0 < M - d.1 - d.2 := by linarith
      have hmul : (2 * t' - 1) * (M - d.1 - d.2) ≤ 0 := by linarith
      have h2t : 2 * t' - 1 ≤ 0 := nonpos_of_mul_nonpos_left hmul hsurp
      linarith

/-- **Pedro & Pierre's Burrito (Post 1)**:
Pedro values the burrito at `$2`, Pierre values it at `$14`. Under TU bargaining,
both Nash and Kalai–Smorodinsky (hence CoCo) split the `$12` surplus 50/50:
the burrito sells for `$8` (yielding `$6` surplus each, total utilities `(8, 6)` above `(2, 0)`). -/
theorem burrito_bargaining :
    let P : BargainingProblem ℚ := { S := { q | q.1 + q.2 ≤ 14 }, d := (2, 0) }
    IsNashSolution P (8, 6) ∧ IsKalaiSmorodinsky P (14, 12) (8, 6) := by
  have h := tuBargaining_nash_ks_eq (14 : ℚ) (2, 0) (by norm_num)
  dsimp only at h
  have h1 : ((14 : ℚ) + 2 - 0) / 2 = 8 := by norm_num
  have h2 : ((14 : ℚ) + 0 - 2) / 2 = 6 := by norm_num
  have h3 : (14 : ℚ) - 0 = 14 := by norm_num
  have h4 : (14 : ℚ) - 2 = 12 := by norm_num
  rw [h1, h2, h3, h4] at h
  exact ⟨h.1, h.2 (by norm_num)⟩

/-! ### §3 ROSE Bargaining, Disagreement-Point Invariance, & Random-Dictator Dominance (Post 4) -/

/-- `u` is the **utopia point** of a 2-player bargaining problem `P`: each coordinate `u.i` is
the maximum utility player `i` can achieve among individually rational feasible points. -/
def IsUtopiaPoint (P : BargainingProblem R) (u : R × R) : Prop :=
  (∀ q ∈ P.S, IsIndividuallyRational P.d q → q.1 ≤ u.1 ∧ q.2 ≤ u.2) ∧
  (∃ y₁, (u.1, y₁) ∈ P.S ∧ IsIndividuallyRational P.d (u.1, y₁)) ∧
  (∃ x₂, (x₂, u.2) ∈ P.S ∧ IsIndividuallyRational P.d (x₂, u.2))

omit [Field R] [IsStrictOrderedRing R] in
/-- The utopia point of a bargaining problem is unique when it exists. -/
theorem isUtopiaPoint_unique {P : BargainingProblem R} {u u' : R × R}
    (hu : IsUtopiaPoint P u) (hu' : IsUtopiaPoint P u') : u = u' := by
  rcases hu with ⟨hub, ⟨y₁, hy₁S, hy₁IR⟩, ⟨x₂, hx₂S, hx₂IR⟩⟩
  rcases hu' with ⟨hub', ⟨y₁', hy₁'S, hy₁'IR⟩, ⟨x₂', hx₂'S, hx₂'IR⟩⟩
  exact Prod.ext
    (le_antisymm (hub' (u.1, y₁) hy₁S hy₁IR).1 (hub (u'.1, y₁') hy₁'S hy₁'IR).1)
    (le_antisymm (hub' (x₂, u.2) hx₂S hx₂IR).2 (hub (x₂', u'.2) hx₂'S hx₂'IR).2)

/-- **ROSE Bargaining Point (Post 4, lines 708–714)**:
Given a feasible utility set `S` with utopia point `u = (u.1, u.2)`, `p ∈ S` is a **ROSE point**
when there exist positive virtual prices `a₁, a₂ > 0` such that:
1. `p` maximizes virtual-currency social welfare `a₁ x + a₂ y` over `S`, and
2. `a₁ (u.1 - p.1) = a₂ (u.2 - p.2)` (equal virtual distance *down from utopia `u`* —
   the exact fixed point of virtual-currency 2-player ROSE, dual to Nash/CoCo's
   `a₁ (p.1 - d.1) = a₂ (p.2 - d.2)`!). -/
def IsROSEBargainingPoint (S : Set (R × R)) (u p : R × R) : Prop :=
  p ∈ S ∧
    ∃ a₁ a₂ : R, 0 < a₁ ∧ 0 < a₂ ∧
      (∀ q ∈ S, a₁ * q.1 + a₂ * q.2 ≤ a₁ * p.1 + a₂ * p.2) ∧
      a₁ * (u.1 - p.1) = a₂ * (u.2 - p.2)

/-- **Scale-and-Shift (Affine) Invariance of ROSE Bargaining Points (Post 4, line 30)**. -/
theorem roseBargaining_affine_invariance {S : Set (R × R)} {u p : R × R}
    {c₁ b₁ c₂ b₂ : R} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsROSEBargainingPoint (affineMap c₁ b₁ c₂ b₂ '' S)
      (affineMap c₁ b₁ c₂ b₂ u) (affineMap c₁ b₁ c₂ b₂ p) ↔
      IsROSEBargainingPoint S u p := by
  have hinj : Function.Injective (affineMap c₁ b₁ c₂ b₂) := by
    intro x y h
    have h1 : c₁ * x.1 + b₁ = c₁ * y.1 + b₁ := congrArg Prod.fst h
    have h2 : c₂ * x.2 + b₂ = c₂ * y.2 + b₂ := congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ hc₁.ne' (by linarith))
      (mul_left_cancel₀ hc₂.ne' (by linarith))
  constructor
  · rintro ⟨⟨p', hp', hp'_eq⟩, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
    rw [hinj hp'_eq] at hp'
    refine ⟨hp', a₁ * c₁, a₂ * c₂, mul_pos ha₁ hc₁, mul_pos ha₂ hc₂, fun q hq => ?_, ?_⟩
    · have h := hsup (affineMap c₁ b₁ c₂ b₂ q) ⟨q, hq, rfl⟩
      simp only [affineMap] at h
      linarith
    · simp only [affineMap] at hdist
      linarith
  · rintro ⟨hpS, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
    refine ⟨⟨p, hpS, rfl⟩, a₁ / c₁, a₂ / c₂, div_pos ha₁ hc₁, div_pos ha₂ hc₂, ?_, ?_⟩
    · rintro _ ⟨q, hqS, rfl⟩
      have h := hsup q hqS
      simp only [affineMap]
      have h1 : a₁ / c₁ * (c₁ * q.1 + b₁) = a₁ * q.1 + a₁ / c₁ * b₁ := by
        field_simp [hc₁.ne']
      have h2 : a₂ / c₂ * (c₂ * q.2 + b₂) = a₂ * q.2 + a₂ / c₂ * b₂ := by
        field_simp [hc₂.ne']
      have h3 : a₁ / c₁ * (c₁ * p.1 + b₁) = a₁ * p.1 + a₁ / c₁ * b₁ := by
        field_simp [hc₁.ne']
      have h4 : a₂ / c₂ * (c₂ * p.2 + b₂) = a₂ * p.2 + a₂ / c₂ * b₂ := by
        field_simp [hc₂.ne']
      linarith
    · simp only [affineMap]
      have h1 : a₁ / c₁ * (c₁ * u.1 + b₁ - (c₁ * p.1 + b₁)) = a₁ * (u.1 - p.1) := by
        field_simp [hc₁.ne']; ring
      have h2 : a₂ / c₂ * (c₂ * u.2 + b₂ - (c₂ * p.2 + b₂)) = a₂ * (u.2 - p.2) := by
        field_simp [hc₂.ne']; ring
      rw [h1, h2, hdist]

omit [IsStrictOrderedRing R] in
/-- **Disagreement-Point Invariance ("Oh No Sharks" Theorem, Post 4, lines 720–739)**:
If two bargaining problems `P₁` and `P₂` share the same feasible set (`P₁.S = P₂.S`), and
`u₁` (utopia of `P₁`) is also a utopia point of `P₂` (i.e., worsening or shifting the
disagreement point does not exclude the dictator points), then any utopia `u₂` of `P₂` equals
`u₁` and the ROSE bargaining points of `(P₁.S, u₁)` and `(P₂.S, u₂)` are identical. -/
theorem roseBargaining_disagreement_invariance {P₁ P₂ : BargainingProblem R} {u₁ u₂ p : R × R}
    (hS : P₁.S = P₂.S) (hu₁_P₂ : IsUtopiaPoint P₂ u₁) (hu₂_P₂ : IsUtopiaPoint P₂ u₂) :
    IsROSEBargainingPoint P₁.S u₁ p ↔ IsROSEBargainingPoint P₂.S u₂ p := by
  rw [hS, isUtopiaPoint_unique hu₁_P₂ hu₂_P₂]

/-- **Random-Dictator Dominance (Post 4, lines 728–740)**:
If `p₁ = (u.1, y₁) ∈ S` (Alice's dictator point) and `p₂ = (x₂, u.2) ∈ S` (Bob's dictator
point), then EVERY ROSE bargaining point `p` for `(S, u)` weakly Pareto-dominates the
Random-Dictator point `((u.1 + x₂)/2, (y₁ + u.2)/2)`! -/
theorem roseBargaining_dominates_randomDictator {S : Set (R × R)} {u p : R × R} {x₂ y₁ : R}
    (hp₁ : (u.1, y₁) ∈ S) (hp₂ : (x₂, u.2) ∈ S)
    (hROSE : IsROSEBargainingPoint S u p) :
    (u.1 + x₂) / 2 ≤ p.1 ∧ (y₁ + u.2) / 2 ≤ p.2 := by
  rcases hROSE with ⟨_, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
  have h1 := hsup (u.1, y₁) hp₁
  have h2 := hsup (x₂, u.2) hp₂
  dsimp only at h1 h2
  have hx : a₁ * (u.1 + x₂) ≤ a₁ * (2 * p.1) := by linarith
  have hy : a₂ * (y₁ + u.2) ≤ a₂ * (2 * p.2) := by linarith
  have hx' : u.1 + x₂ ≤ 2 * p.1 := le_of_mul_le_mul_left hx ha₁
  have hy' : y₁ + u.2 ≤ 2 * p.2 := le_of_mul_le_mul_left hy ha₂
  exact ⟨by linarith, by linarith⟩

/-- **Nash Fails Random-Dictator Dominance While ROSE Succeeds (Post 4, line 784)**:
On the triangle `S = { (x, y) | 0 ≤ x, 0 ≤ y, 9 x + y ≤ 10, x ≤ 1 }` with `d = (0, 0)`,
dictator points `(1, 1)` and `(0, 10)`, utopia `u = (1, 10)`, and Random-Dictator point
`(1/2, 11/2)`:
- The **ROSE point** is `(1/2, 11/2)` (matching and weakly dominating Random Dictator!).
- The **Nash bargaining solution** is `(5/9, 5)` — giving Bob **`5 < 11/2`**, strictly worse
  than flipping a coin to choose a dictator! -/
theorem nash_not_dominating_randomDictator :
    let S : Set (ℚ × ℚ) := { q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 9 * q.1 + q.2 ≤ 10 ∧ q.1 ≤ 1 }
    let P : BargainingProblem ℚ := { S := S, d := (0, 0) }
    IsROSEBargainingPoint S (1, 10) (1 / 2, 11 / 2) ∧
    IsNashSolution P (5 / 9, 5) ∧
    (5 : ℚ) < (1 + 10) / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · refine ⟨by norm_num, 9, 1, by norm_num, by norm_num, fun q hq => ?_, by norm_num⟩
    rcases hq with ⟨_, _, hline, _⟩
    linarith
  · refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun q hq _ => ?_⟩
    rcases hq with ⟨hq1, hq2, hline, _⟩
    simp only [sub_zero]
    nlinarith [sq_nonneg (9 * q.1 - 5)]

/-- **Widget Sale (Post 4, line 716)**: Alice values a widget at `$5` and Bob at `$13`.
On the TU frontier `x + y ≤ 13` with disagreement `(5, 0)` and utopia `(13, 8)`, the
ROSE bargaining point is `(9, 4)` (widget sells for `$9`), agreeing with Nash,
Kalai–Smorodinsky, and CoCo! -/
theorem roseBargaining_tu_widget :
    let S : Set (ℚ × ℚ) := { q | q.1 + q.2 ≤ 13 }
    IsROSEBargainingPoint S (13, 8) (9, 4) := by
  refine ⟨by norm_num, 1, 1, by norm_num, by norm_num, fun q hq => ?_, by norm_num⟩
  have hq' : q.1 + q.2 ≤ 13 := hq
  linarith

end AxiomaticBargaining

end Rati.Bargaining
