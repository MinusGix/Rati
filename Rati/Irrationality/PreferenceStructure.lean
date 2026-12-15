/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Irrationality.SoftEdges
import Rati.Irrationality.Quantilization

/-!
# Satiation, control and preferences over policies

The first section varies total resources while keeping the utility scale fixed.
The second compares policies using a finite cost for exceeding a density cap.
All statements concern given preferences. See `docs/PREFERENCE_STRUCTURE.md`
for the separate questions of learning these preferences and retaining them.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section Resources

omit [IsStrictOrderedRing R] in
/-- A target expressed in fractions stays unchanged as the resource endowment grows. -/
theorem fraction_prize_scale_invariant (f : R → R) (e : R) {r : R} (hr : 0 < r) :
    f (r / r) - f (e * r / r) = f 1 - f e := by
  rw [div_self hr.ne', mul_div_cancel_right₀ _ hr.ne']

/-- The full-resource advantage over a share s² has a sharp, scale-free upper bound.
The squared remainder locates the worst case without requiring square roots in R. -/
theorem concave_prize_slack {r κ s : R} (hr : 0 < r) (hk : 0 < κ) (hs : 0 < s) :
    (1 - s) / (1 + s) - (concaveUtil κ r - concaveUtil κ (s ^ 2 * r)) =
      (1 - s) / (1 + s) * (s * r - κ) ^ 2 / ((r + κ) * (s ^ 2 * r + κ)) := by
  unfold concaveUtil
  field_simp
  ring

/-- At fixed 0 < s < 1, the largest remaining prize occurs exactly at s * r = κ. -/
theorem concave_prize_peak {r κ s : R} (hr : 0 < r) (hk : 0 < κ)
    (hs : 0 < s) (hs' : s < 1) :
    let prize := concaveUtil κ r - concaveUtil κ (s ^ 2 * r)
    prize ≤ (1 - s) / (1 + s) ∧ (prize = (1 - s) / (1 + s) ↔ s * r = κ) := by
  intro prize
  have h := concave_prize_slack hr hk hs
  have hp : 0 < (1 - s) / (1 + s) := div_pos (sub_pos.mpr hs') (by positivity)
  have hd : 0 < (r + κ) * (s ^ 2 * r + κ) := by positivity
  change (1 - s) / (1 + s) - prize = _ at h
  constructor
  · rw [← sub_nonneg, h]
    exact div_nonneg (mul_nonneg hp.le (sq_nonneg _)) hd.le
  · rw [eq_comm, ← sub_eq_zero, h, div_eq_zero_iff, mul_eq_zero]
    simp [hp.ne', hd.ne', sub_eq_zero]

/-- Art and control enter the same capped objective. At fixed art output x,
the reward from control is exactly the smaller of its own value and remaining room. -/
theorem control_gain_shared_cap {x k d : R} (hd : 0 ≤ d) :
    min k (x + d) - min k x = min d (max 0 (k - x)) := by
  rcases le_total k x with h | h
  · rw [min_eq_left (by linarith : k ≤ x + d), min_eq_left h, sub_self,
      max_eq_left (by linarith : k - x ≤ 0), min_eq_right hd]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    rcases le_total k (x + d) with h' | h'
    · rw [min_eq_left h', min_eq_right (by linarith : k - x ≤ d)]
    · rw [min_eq_right h', min_eq_left (by linarith : d ≤ k - x)]
      ring

/-- A separate additive preference for control survives any amount of art.
At the shared cap the two models disagree despite agreeing when control is absent. -/
theorem art_and_control_disagree {x k d : R} (hx : k ≤ x) (hd : 0 < d) :
    min k (x + d) = min k x ∧ min k x < min k x + d := by
  rw [min_eq_left (by linarith : k ≤ x + d), min_eq_left hx]
  exact ⟨rfl, by linarith⟩

/-- A sufficient strict margin against a specified alternative, allowing the human
advantage to be underestimated and the parts of the residual gain to be overestimated.
Apply separately to each alternative and each possible model. -/
theorem hybrid_prefers_peace_of_bounds {α h₀ h₁ a₀ a₁ g b c : R}
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hh : g ≤ h₀ - h₁) (hu : a₁ - a₀ ≤ b + c)
    (hmargin : α * (b + c) < (1 - α) * g) :
    hybridObj α h₁ a₁ < hybridObj α h₀ a₀ := by
  unfold hybridObj
  linarith [mul_le_mul_of_nonneg_left hu ha,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ha')]

end Resources

section Policies

variable {A : Type*} [Fintype A]

/-- Total probability allocated above the reference caps. -/
def excessMass (base p : ProbDist A R) (q : R) : R :=
  ∑ a : A, max (p a - base a / q) 0

/-- A preference over lotteries with a finite cost per unit of excess probability. -/
def policyUtility (base p : ProbDist A R) (q cost : R) (f : A → R) : R :=
  p.expect f - cost * excessMass base p q

theorem excessMass_eq_zero_iff (base p : ProbDist A R) (q : R) :
    excessMass base p q = 0 ↔ ∀ a, p a ≤ base a / q := by
  unfold excessMass
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)]
  simp

variable [Nonempty A]

/-- With a fixed base, no policy can gain more than the score headroom above
the quantile threshold times the excess probability. Ties are allowed. -/
theorem expect_gain_le_excessMass (base p : ProbDist A R) (q : R)
    (hq : 0 < q) (hq' : q ≤ 1) (f : A → R) :
    p.expect f - quantilizeValue base q hq hq' f ≤
      (finMax f - quantileThreshold base q hq' f) * excessMass base p q := by
  let σ := quantilizePolicy base q hq hq' f
  let v := quantileThreshold base q hq' f
  have hv : v ≤ finMax f := by
    obtain ⟨a, _, heq⟩ := Finset.exists_mem_eq_sup' (quantileElig_nonempty base hq' f) f
    unfold v quantileThreshold
    rw [heq]
    exact le_finMax f a
  have hpoint (a : A) : (p a - σ a) * (f a - v) ≤
      (finMax f - v) * max (p a - base a / q) 0 := by
    have hnn := mul_nonneg (sub_nonneg.mpr hv) (le_max_right (p a - base a / q) 0)
    rcases lt_trichotomy v (f a) with h | h | h
    · have he : σ a = base a / q := by
        dsimp only [σ, quantilizePolicy]
        exact ite_eq_left h
      rw [he, mul_comm (finMax f - v)]
      exact mul_le_mul (le_max_left _ _) (sub_le_sub (le_finMax f a) le_rfl)
        (sub_nonneg.mpr h.le) (le_max_right _ _)
    · rw [← h, sub_self, mul_zero]
      exact hnn
    · have he : σ a = 0 := by
        dsimp only [σ, quantilizePolicy]
        rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne]
      rw [he, sub_zero]
      exact (mul_nonpos_of_nonneg_of_nonpos (p.nonneg a) (sub_nonpos.mpr h.le)).trans hnn
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
  rw [← Finset.mul_sum] at h
  have he : ∑ a : A, (p a - σ a) * (f a - v) =
      p.expect f - σ.expect f - (∑ a : A, p a - ∑ a : A, σ a) * v := by
    unfold ProbDist.expect
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [he, p.sum_eq_one, σ.sum_eq_one, sub_self, zero_mul, sub_zero] at h
  exact h

/-- If at least q of the base consists of plans within d of optimal, then the
score gain available by abandoning the quantilizer is at most d per unit of
excess probability. The set G can be chosen to contain only peaceful plans. -/
theorem quantile_headroom_of_abundant_plans (base : ProbDist A R) (q : R)
    (hq : 0 < q) (hq' : q ≤ 1) (f : A → R) (G : Finset A) {d : R}
    (hm : q ≤ ∑ a ∈ G, base a) (hgood : ∀ a ∈ G, finMax f - f a ≤ d) :
    finMax f - quantileThreshold base q hq' f ≤ d := by
  by_contra! h
  apply (strictMass_quantileThreshold_lt base hq hq' f).not_ge
  refine hm.trans ?_
  unfold strictMass
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) ?_)
  · refine Finset.sum_le_sum fun a ha => ?_
    rw [ite_eq_left (by linarith [hgood a ha] : quantileThreshold base q hq' f < f a)]
  · intro a _ _
    split <;> simp [base.nonneg]

/-- At full satiation on at least q of the base, ordinary expected score
maximization cannot improve on quantilization, even with the cap removed. -/
theorem satiation_removes_bypass_gain (base p : ProbDist A R) (q : R)
    (hq : 0 < q) (hq' : q ≤ 1) (f : A → R) (G : Finset A)
    (hm : q ≤ ∑ a ∈ G, base a) (hsat : ∀ a ∈ G, f a = finMax f) :
    p.expect f ≤ quantilizeValue base q hq hq' f := by
  have hv := quantile_headroom_of_abundant_plans base q hq hq' f G (d := 0) hm
    (fun a ha => by rw [hsat a ha, sub_self])
  have he : 0 ≤ excessMass base p q := Finset.sum_nonneg fun _ _ => le_max_right _ _
  exact sub_nonpos.mp ((expect_gain_le_excessMass base p q hq hq' f).trans
    (mul_nonpos_of_nonpos_of_nonneg hv he))

/-- The canonical quantilizer pays no penalty. -/
theorem policyUtility_quantile (base : ProbDist A R) (q cost : R)
    (hq : 0 < q) (hq' : q ≤ 1) (f : A → R) :
    policyUtility base (quantilizePolicy base q hq hq' f) q cost f =
      quantilizeValue base q hq hq' f := by
  unfold policyUtility
  rw [(excessMass_eq_zero_iff _ _ _).mpr (quantilizePolicy_le_div_q base q hq hq' f),
    mul_zero, sub_zero]
  rfl

/-- An exact penalty. At the stated cost the quantilizer is optimal over all
policies, including policies that violate the original density cap. -/
theorem quantile_maximizes_policyUtility (base p : ProbDist A R) (q cost : R)
    (hq : 0 < q) (hq' : q ≤ 1) (f : A → R)
    (hc : finMax f - quantileThreshold base q hq' f ≤ cost) :
    policyUtility base p q cost f ≤
      policyUtility base (quantilizePolicy base q hq hq' f) q cost f := by
  rw [policyUtility_quantile]
  have h0 : 0 ≤ excessMass base p q := Finset.sum_nonneg fun _ _ => le_max_right _ _
  unfold policyUtility
  linarith [expect_gain_le_excessMass base p q hq hq' f, mul_le_mul_of_nonneg_right hc h0]

/-- A strict cost margin converts optimization error into an event probability budget.
Taking δ = 0 forces every optimum to respect all caps. -/
theorem policyUtility_event_le (base p : ProbDist A R) (q cost δ : R)
    (hq : 0 < q) (hq' : q ≤ 1) (f : A → R)
    (hc : finMax f - quantileThreshold base q hq' f < cost)
    (hnear : quantilizeValue base q hq hq' f - δ ≤ policyUtility base p q cost f)
    (E : Finset A) :
    ∑ a ∈ E, p a ≤ (∑ a ∈ E, base a) / q +
      δ / (cost - (finMax f - quantileThreshold base q hq' f)) := by
  have hmass : excessMass base p q ≤
      δ / (cost - (finMax f - quantileThreshold base q hq' f)) := by
    rw [le_div_iff₀ (sub_pos.mpr hc)]
    unfold policyUtility at hnear
    linarith [expect_gain_le_excessMass base p q hq hq' f]
  rw [← sub_le_iff_le_add', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact le_trans (Finset.sum_le_sum (fun a _ => le_max_left _ 0))
    (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun _ _ _ => le_max_right _ _)) hmass)

omit [Nonempty A] in
/-- If the reference can be set to the candidate policy itself, every policy
escapes the penalty, even for an arbitrarily high cost. -/
theorem policyUtility_own_base (p : ProbDist A R) (q cost : R)
    (hq : 0 < q) (hq' : q ≤ 1) (f : A → R) :
    policyUtility p p q cost f = p.expect f := by
  have h : excessMass p p q = 0 := by
    refine (excessMass_eq_zero_iff _ _ _).mpr fun a => (le_div_iff₀ hq).mpr ?_
    exact mul_le_of_le_one_right (p.nonneg a) hq'
  rw [policyUtility, h, mul_zero, sub_zero]

end Policies

end Rati.Irrationality
