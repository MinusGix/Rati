/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-!
# What can and cannot settle a belief at zero

An event of probability zero has finitely many outcomes. Suppose a rule assigns to it a set of
laws, using nothing except the law outside the event. Then it cannot see how finely the outcomes
were listed. If merging outcomes never leads out of its answers, it must allow every law
(`law_only_is_ignorant`).

Now add independent sites where the agent's choice could have wobbled. As the wobble rates vanish,
the beliefs that can be reached are exactly the mixtures of what each site says
(`belief_at_zero_eq_mixtures`). What happens when several sites wobble together does not matter.

See `docs/threads/PROBABILITY_ZERO.md`, Claims A and B.
-/

-- The new `Convexity.StdSimplex` does not yet have the topology used here.
set_option linter.deprecated false

namespace Rati.Math.NullSites

open Finset Filter Topology

/-- Merge outcomes along `q`, adding their probabilities. -/
def merge {ι κ : Type} [Fintype ι] [DecidableEq κ] (q : ι → κ) (p : ι → ℝ) : κ → ℝ :=
  fun j => ∑ i with q i = j, p i

/-- **Claim A.** Let `S ι` be the laws a rule allows on a null event with outcomes `ι`. If the
sets are nonempty, closed, convex, and respect merging, they contain every law. -/
theorem law_only_is_ignorant (S : ∀ ι : Type, [Fintype ι] → Set (ι → ℝ))
    (hsub : ∀ (ι : Type) [Fintype ι], S ι ⊆ stdSimplex ℝ ι)
    (hne : ∀ (ι : Type) [Fintype ι] [Nonempty ι], (S ι).Nonempty)
    (hclosed : ∀ (ι : Type) [Fintype ι], IsClosed (S ι))
    (hconv : ∀ (ι : Type) [Fintype ι], Convex ℝ (S ι))
    (hmerge : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (q : ι → κ),
      Function.Surjective q → ∀ p ∈ S ι, merge q p ∈ S κ)
    (κ : Type) [Fintype κ] : S κ = stdSimplex ℝ κ := by
  classical
  refine (hsub κ).antisymm ?_
  rw [← convexHull_basis_eq_stdSimplex]
  refine convexHull_min ?_ (hconv κ)
  rintro _ ⟨e, rfl⟩
  have : Nonempty κ := ⟨e⟩
  -- With `m + 1` copies of the event, some copy has mass at most `1 / (m + 1)`.
  have step : ∀ m : ℕ, ∃ r ∈ S κ, ∀ j, |r j - (if e = j then 1 else 0)| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨p, hp⟩ := hne (Fin (m + 1) × κ)
    obtain ⟨hp0, hp1⟩ := hsub _ hp
    obtain ⟨b, hb⟩ : ∃ b : Fin (m + 1), ∑ j, p (b, j) ≤ 1 / ((m : ℝ) + 1) := by
      by_contra hcon
      push Not at hcon
      have : (1 : ℝ) < ∑ b : Fin (m + 1), ∑ j, p (b, j) := by
        calc (1 : ℝ) = ∑ _b : Fin (m + 1), 1 / ((m : ℝ) + 1) := by
              simp; field_simp
          _ < _ := Finset.sum_lt_sum_of_nonempty univ_nonempty fun b _ => hcon b
      rw [← Fintype.sum_prod_type'] at this
      exact absurd hp1 (ne_of_gt this)
    let q : Fin (m + 1) × κ → κ := fun i => if i.1 = b then i.2 else e
    have hq : Function.Surjective q := fun j => ⟨(b, j), by simp [q]⟩
    have hr := hmerge _ κ q hq p hp
    obtain ⟨hr0, hr1⟩ := hsub _ hr
    have off : ∀ j, e ≠ j → merge q p j ≤ p (b, j) := by
      intro j hj
      unfold merge
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := {(b, j)}) ?_ fun i _ _ => hp0 i).trans
        (by simp)
      rintro ⟨c, k⟩ hi
      simp only [mem_filter, mem_univ, true_and, q] at hi
      by_cases hc : c = b
      · simp_all
      · simp_all
    have hoff : ∑ j ∈ univ.erase e, merge q p j ≤ 1 / ((m : ℝ) + 1) := by
      refine (Finset.sum_le_sum fun j hj => off j (Finset.ne_of_mem_erase hj).symm).trans ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => hp0 _).trans hb
    refine ⟨_, hr, fun j => ?_⟩
    by_cases hj : e = j
    · subst hj
      have := Finset.add_sum_erase univ (merge q p) (mem_univ e)
      rw [hr1] at this
      have h0 : 0 ≤ ∑ j ∈ univ.erase e, merge q p j := Finset.sum_nonneg fun j _ => hr0 j
      rw [if_pos rfl, abs_le]
      constructor <;> linarith
    · rw [if_neg hj, sub_zero, abs_of_nonneg (hr0 j)]
      exact (Finset.single_le_sum (fun j _ => hr0 j) (mem_erase.mpr ⟨Ne.symm hj, mem_univ j⟩)).trans
        hoff
  choose r hrS hr using step
  refine (hclosed κ).mem_of_tendsto (f := r) (b := atTop) (tendsto_pi_nhds.mpr fun j => ?_)
    (Eventually.of_forall hrS)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun m => by rw [Real.dist_eq]; exact hr m j)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Claim B: wobbling sites -/

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- The chance that exactly the sites in `S` wobble. -/
def only (ε : I → ℝ) (S : Finset I) : ℝ := (∏ i ∈ S, ε i) * ∏ i ∈ Sᶜ, (1 - ε i)

/-- The world when site `i` wobbles at rate `ε i`, independently, and `R S` describes the world in
which exactly the sites in `S` wobbled. -/
def world (R : Finset I → Ω → ℝ) (ε : I → ℝ) (ω : Ω) : ℝ := ∑ S, only ε S * R S ω

open Classical in
/-- Bayes' rule for a finite law. -/
noncomputable def given (E : Finset Ω) (P : Ω → ℝ) (ω : Ω) : ℝ :=
  if ω ∈ E then P ω / ∑ x ∈ E, P x else 0

omit [Fintype I] in
theorem one_sub_sum_le (ε : I → ℝ) (h : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) (S : Finset I) :
    1 - ∑ i ∈ S, ε i ≤ ∏ i ∈ S, (1 - ε i) ∧ 0 ≤ ∏ i ∈ S, (1 - ε i) ∧ ∏ i ∈ S, (1 - ε i) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨a0, a1⟩ := h a
    refine ⟨?_, mul_nonneg (by linarith) h2, by nlinarith⟩
    nlinarith [mul_nonneg a0 (sub_nonneg.mpr h3)]

/-- Only single wobbles matter to first order. -/
theorem only_error (ε : I → ℝ) (h : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) (S : Finset I) (hS : S ≠ ∅) :
    |only ε S - ∑ i, if S = {i} then ε i else 0| ≤ (∑ i, ε i) ^ 2 := by
  have hle : ∀ i, ε i ≤ ∑ j, ε j := fun i =>
    Finset.single_le_sum (fun j _ => (h j).1) (mem_univ i)
  have hs : 0 ≤ ∑ j, ε j := Finset.sum_nonneg fun j _ => (h j).1
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  obtain ⟨p1, p2, p3⟩ := one_sub_sum_le ε h Sᶜ
  by_cases h1 : S = {i}
  · subst h1
    have hc : ∑ j ∈ ({i} : Finset I)ᶜ, ε j ≤ ∑ j, ε j :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (h j).1
    have e : ∑ j, (if ({i} : Finset I) = {j} then ε j else 0) = ε i := by simp
    rw [e, only, Finset.prod_singleton, abs_le]
    constructor <;> nlinarith [hle i, (h i).1]
  · obtain ⟨j, hj, hij⟩ : ∃ j ∈ S, j ≠ i := by
      by_contra hcon
      push Not at hcon
      exact h1 (Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, hcon⟩)
    have hz : ∑ k, (if S = {k} then ε k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro rfl
      exact hij ((mem_singleton.mp hj).trans (mem_singleton.mp hi).symm)
    have hp : ∏ k ∈ S, ε k ≤ ε i * ε j := by
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase (S.erase i) _
        (mem_erase.mpr ⟨hij, hj⟩), ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (h i).1 (h j).1)
        (Finset.prod_le_one₀ (fun k _ => (h k).1) fun k _ => (h k).2)
    have hp0 : 0 ≤ ∏ k ∈ S, ε k := Finset.prod_nonneg fun k _ => (h k).1
    rw [hz, sub_zero, only, abs_of_nonneg (mul_nonneg hp0 p2)]
    calc _ ≤ ∏ k ∈ S, ε k := mul_le_of_le_one_right hp0 p3
      _ ≤ ε i * ε j := hp
      _ ≤ (∑ j, ε j) ^ 2 := by
        rw [sq]; exact mul_le_mul (hle i) (hle j) (h j).1 hs

variable {R : Finset I → Ω → ℝ} {E : Finset Ω}

omit [Fintype Ω] in
/-- The world is described by single wobbles, up to the square of the total rate. -/
theorem world_error {R : Finset I → Ω → ℝ} {E : Finset Ω} (hR : ∀ S ω, 0 ≤ R S ω ∧ R S ω ≤ 1) (h0 : ∀ ω ∈ E, R ∅ ω = 0) (ε : I → ℝ)
    (h : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) {x : Ω} (hx : x ∈ E) :
    |world R ε x - ∑ i, ε i * R {i} x| ≤ Fintype.card (Finset I) * (∑ i, ε i) ^ 2 := by
  have e : ∑ i, ε i * R {i} x = ∑ S, (∑ i, if S = {i} then ε i else 0) * R S x := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_mul]
  rw [world, e, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _S : Finset I, (∑ i, ε i) ^ 2 := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (hR S x).1]
        by_cases hS : S = ∅
        · subst hS; rw [h0 x hx, mul_zero]; positivity
        · exact (mul_le_of_le_one_right (abs_nonneg _) (hR S x).2).trans (only_error _ h S hS)
    _ = _ := by simp

theorem ratio_error {N a l b e e' : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 ≤ l) (hlb : l ≤ b)
    (h1 : |N - l| ≤ e) (h2 : |a - b| ≤ e') : |N / a - l / b| ≤ (e + e') / a := by
  have h : N / a - l / b = ((N - l) - l / b * (a - b)) / a := by field_simp; ring
  rw [h, abs_div, abs_of_pos ha]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 ?_)) ha.le
  rw [abs_mul, abs_of_nonneg (div_nonneg hl hb.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hb).mpr hlb)).trans h2

set_option maxHeartbeats 800000 in
-- One long estimate: the limit exceeds the default budget for a single declaration.
/-- As the rates vanish, the belief given `E` approaches the belief from single wobbles. -/
theorem given_world_sub (hR : ∀ S ω, 0 ≤ R S ω ∧ R S ω ≤ 1) (h0 : ∀ ω ∈ E, R ∅ ω = 0)
    (hE : ∀ i, 0 < ∑ x ∈ E, R {i} x) [Nonempty I] {ε : ℕ → I → ℝ}
    (hε : ∀ k i, 0 < ε k i ∧ ε k i ≤ 1) (hlim : ∀ i, Tendsto (fun k => ε k i) atTop (𝓝 0)) (ω : Ω) :
    Tendsto (fun k => given E (world R (ε k)) ω - given E (fun x => ∑ i, ε k i * R {i} x) ω) atTop
      (𝓝 0) := by
  classical
  by_cases hω : ω ∈ E
  swap
  · simp [given, hω]
  let s : ℕ → ℝ := fun k => ∑ i, ε k i
  have hs : ∀ k, 0 < s k := fun k => Finset.sum_pos (fun i _ => (hε k i).1) univ_nonempty
  have hs0 : Tendsto s atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => hlim i
  obtain ⟨K, hK, herr⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ k, ∀ x ∈ E,
      |world R (ε k) x - ∑ i, ε k i * R {i} x| ≤ K * (∑ i, ε k i) ^ 2 :=
    ⟨_, Nat.cast_nonneg _, fun k x hx =>
      world_error hR h0 (ε k) (fun i => ⟨(hε k i).1.le, (hε k i).2⟩) hx⟩
  have err : ∀ k, ∀ x ∈ E, |world R (ε k) x - ∑ i, ε k i * R {i} x| ≤ K * s k ^ 2 := herr
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => ∑ x ∈ E, R {i} x
  obtain ⟨c, hc, hci⟩ : ∃ c, 0 < c ∧ ∀ i, c ≤ ∑ x ∈ E, R {i} x := ⟨_, hE i₀, hi₀⟩
  let L : ℕ → Ω → ℝ := fun k x => ∑ i, ε k i * R {i} x
  have hL : ∀ k x, 0 ≤ L k x := fun k x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hε k i).1.le (hR _ _).1
  have hb : ∀ k, c * s k ≤ ∑ x ∈ E, L k x := by
    intro k
    simp only [L]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_left (hci i) (hε k i).1.le
  let C : ℝ := K * (1 + E.card) * (2 / c)
  have hsmall : ∀ᶠ k in atTop, E.card * K * s k < c / 2 := by
    have : Tendsto (fun k => (E.card : ℝ) * K * s k) atTop (𝓝 0) := by
      simpa using hs0.const_mul ((E.card : ℝ) * K)
    exact this.eventually_lt_const (half_pos hc)
  have hCs : Tendsto (fun k => C * s k) atTop (𝓝 0) := by simpa using hs0.const_mul C
  refine squeeze_zero_norm' (E := ℝ) (a := fun k => C * s k) ?_ hCs
  filter_upwards [hsmall] with k hk
  have e1 := err k ω hω
  have e2 : |∑ x ∈ E, world R (ε k) x - ∑ x ∈ E, L k x| ≤ E.card * (K * s k ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x hx => err k x hx).trans ?_
    simp
  simp only [given, hω, ite_true, Real.norm_eq_abs]
  change |world R (ε k) ω / ∑ x ∈ E, world R (ε k) x - L k ω / ∑ x ∈ E, L k x| ≤ C * s k
  change |world R (ε k) ω - L k ω| ≤ _ at e1
  have hLb : L k ω ≤ ∑ x ∈ E, L k x := Finset.single_le_sum (fun x _ => hL k x) hω
  have hsk := hs k
  have hb0 : 0 < ∑ x ∈ E, L k x := (mul_pos hc hsk).trans_le (hb k)
  have ha : c / 2 * s k ≤ ∑ x ∈ E, world R (ε k) x := by
    have h1 := (abs_le.mp e2).1
    have h2 := hb k
    have h3 := mul_lt_mul_of_pos_right hk hsk
    linarith [show E.card * K * s k * s k = E.card * (K * s k ^ 2) by ring]
  have ha0 := (mul_pos (half_pos hc) hsk).trans_le ha
  refine (ratio_error ha0 hb0 (hL k ω) hLb e1 e2).trans ?_
  rw [div_le_iff₀ ha0]
  calc K * s k ^ 2 + E.card * (K * s k ^ 2) = C * s k * (c / 2 * s k) := by
        simp only [C]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

omit [DecidableEq I] [Fintype Ω] in
/-- The belief from single wobbles is a mixture of what each site says. -/
theorem given_single {R : Finset I → Ω → ℝ} {E : Finset Ω} (hE : ∀ i, 0 < ∑ x ∈ E, R {i} x)
    (δ : I → ℝ) (ω : Ω) :
    given E (fun x => ∑ i, δ i * R {i} x) ω =
      ∑ i, (δ i * ∑ x ∈ E, R {i} x) / (∑ j, δ j * ∑ x ∈ E, R {j} x) * given E (R {i}) ω := by
  classical
  by_cases hω : ω ∈ E
  · simp only [given, hω, ite_true]
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hE i).ne'
    field_simp
  · simp [given, hω]

/-- **Claim B.** Each site can reach `E`, and without a wobble `E` does not happen. As the rates
vanish in all possible ways, the limiting beliefs given `E` are exactly the mixtures of the beliefs
from each site. -/
theorem belief_at_zero_eq_mixtures [Nonempty I] (hR : ∀ S ω, 0 ≤ R S ω ∧ R S ω ≤ 1)
    (h0 : ∀ ω ∈ E, R ∅ ω = 0) (hE : ∀ i, 0 < ∑ x ∈ E, R {i} x) :
    {ν : Ω → ℝ | ∃ ε : ℕ → I → ℝ, (∀ k i, 0 < ε k i ∧ ε k i ≤ 1) ∧
      (∀ i, Tendsto (fun k => ε k i) atTop (𝓝 0)) ∧
      Tendsto (fun k => given E (world R (ε k))) atTop (𝓝 ν)} =
    convexHull ℝ (Set.range fun i => given E (R {i})) := by
  classical
  ext ν
  constructor
  · rintro ⟨ε, hε, hlim, hν⟩
    have hν' : Tendsto (fun k => given E (fun x => ∑ i, ε k i * R {i} x)) atTop (𝓝 ν) := by
      refine tendsto_pi_nhds.mpr fun ω => ?_
      simpa using (tendsto_pi_nhds.mp hν ω).sub (given_world_sub hR h0 hE hε hlim ω)
    refine ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed.mem_of_tendsto hν'
      (Eventually.of_forall fun k => ?_)
    have hD : 0 < ∑ j, ε k j * ∑ x ∈ E, R {j} x :=
      Finset.sum_pos (fun j _ => mul_pos (hε k j).1 (hE j)) univ_nonempty
    have e : given E (fun x => ∑ i, ε k i * R {i} x) =
        ∑ i, ((ε k i * ∑ x ∈ E, R {i} x) / ∑ j, ε k j * ∑ x ∈ E, R {j} x) • given E (R {i}) := by
      funext ω
      rw [given_single hE]
      simp
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem
      (fun i _ => div_nonneg (mul_nonneg (hε k i).1.le (hE i).le) hD.le) ?_
      fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
    rw [← Finset.sum_div, div_self hD.ne']
  · intro hν
    let v : I → Ω → ℝ := fun i => given E (R {i})
    obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ : ν ∈ Fintype.linearCombination ℝ v '' stdSimplex ℝ I := by
      refine convexHull_min ?_ ((convex_stdSimplex ℝ I).linear_image _) hν
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, by
        simp [Fintype.linearCombination_apply_single, v]⟩
    let q : I → ℝ := fun i => ∑ x ∈ E, R {i} x
    have hq : ∀ i, 0 < q i := hE
    let B : ℝ := ∑ i, 2 / q i
    have hB : ∀ i, 2 / q i ≤ B := fun i =>
      Finset.single_le_sum (fun j _ => (div_pos two_pos (hq j)).le) (mem_univ i)
    have hB0 : 0 < B := (div_pos two_pos (hq (Classical.arbitrary I))).trans_le (hB _)
    let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hδ : ∀ k, 0 < δ k ∧ δ k ≤ 1 := fun k => ⟨by positivity, by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
    have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha1' : ∀ i, a i ≤ 1 := fun i =>
      (Finset.single_le_sum (fun j _ => ha0 j) (mem_univ i)).trans ha1.le
    -- Rates proportional to `a i / q i`, nudged to be positive.
    let ε : ℕ → I → ℝ := fun k i => δ k * (a i + δ k) / (q i * B)
    have hε : ∀ k i, 0 < ε k i ∧ ε k i ≤ 1 := by
      intro k i
      have h1 := hδ k
      have h2 := hq i
      have h3 := ha0 i
      refine ⟨div_pos (mul_pos h1.1 (by linarith)) (mul_pos h2 hB0), ?_⟩
      rw [div_le_one (mul_pos h2 hB0)]
      have h4 : 2 ≤ q i * B := by
        have := hB i
        rw [div_le_iff₀ h2] at this
        linarith
      nlinarith [ha1' i]
    have hlim : ∀ i, Tendsto (fun k => ε k i) atTop (𝓝 0) := by
      intro i
      have := (hδ0.mul (hδ0.const_add (a i))).div_const (q i * B)
      simpa using this
    refine ⟨ε, hε, hlim, tendsto_pi_nhds.mpr fun ω => ?_⟩
    have hsum : ∀ k, ∑ j, ε k j * q j = δ k * (1 + Fintype.card I * δ k) / B := by
      intro k
      have : ∀ j, ε k j * q j = δ k / B * (a j + δ k) := fun j => by
        have := (hq j).ne'
        simp only [ε]
        field_simp
      simp only [this]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ha1]
      simp
      ring
    have hw : ∀ i, Tendsto (fun k => ε k i * q i / ∑ j, ε k j * q j) atTop (𝓝 (a i)) := by
      intro i
      have h1 : Tendsto (fun k => (a i + δ k) / (1 + Fintype.card I * δ k)) atTop
          (𝓝 ((a i + 0) / (1 + Fintype.card I * 0))) :=
        (hδ0.const_add _).div ((hδ0.const_mul _).const_add _) (by simp)
      simp only [add_zero, mul_zero, div_one] at h1
      refine h1.congr fun k => ?_
      rw [hsum]
      have h2 := (hq i).ne'
      have h3 := (hδ k).1.ne'
      have h4 : (1 : ℝ) + Fintype.card I * δ k ≠ 0 := by
        have := (hδ k).1
        positivity
      simp only [ε]
      field_simp
    have hsingle : Tendsto (fun k => given E (fun x => ∑ i, ε k i * R {i} x) ω) atTop
        (𝓝 (∑ i, a i * v i ω)) := by
      simp only [given_single hE]
      exact tendsto_finsetSum univ fun i _ => (hw i).mul_const _
    have := (given_world_sub hR h0 hE hε hlim ω).add hsingle
    simpa [Fintype.linearCombination_apply] using this

end Rati.Math.NullSites
