/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContext
import Rati.LogicalInduction.Core
import Rati.LogicalInduction.NonDogmatism

/-!
# A fixed miss on every sufficiently late date

If no strictly positive weights on the surviving hypotheses meet all affine
constraints, a small finite subsystem defeats *every* safe market. In each
market one fixed equation in this subsystem is missed by a fixed positive
amount on every sufficiently late date. The equation and margin can depend
on the market. This is stronger than incompatibility with exact equality.
-/

namespace Rati.Bridge.RestrictedContext

open Finset Rati.LogicalInduction Rati.Math.Stiemke

variable {H Φ I : Type} {W : WorldStream H} {v : H → Φ → ℚ} {P : Market Φ ℚ}

/-- A single synthetic claim can be traded by rescaling its underlying
basket. No named claim for the basket is needed in the original language. -/
theorem basket (safe : IsLogicalInductorStream W v Set.univ P)
    (q : Portfolio Φ ℚ) (b D : ℚ) :
    IsLogicalInductorStream W (fun w (_ : Unit) => (value (v w) q - b) / D)
      Set.univ (fun n _ => (value (P n) q - b) / D) := by
  intro T _ bad
  let U := fun n => (T n () / D) • q
  apply safe U (Set.mem_univ _)
  have eq (w : H) (N : ℕ) :
      worldProfit P v U w N =
        worldProfit (fun n _ => (value (P n) q - b) / D)
          (fun w (_ : Unit) => (value (v w) q - b) / D) T w N := by
    refine sum_congr rfl fun n _ => ?_
    have leg : T n = Finsupp.single () (T n ()) := by ext; simp
    unfold dayProfit U
    rw [portfolioProfit_smul, portfolioProfit_eq_sub]
    conv_rhs => rw [leg, portfolioProfit_single]
    unfold value
    ring
  simpa only [ExploitsStream, BoundedBelowStream, UnboundedAboveStream, eq] using bad

variable [Finite H]

private theorem on_limit (safe : IsLogicalInductorStream W v Set.univ P) :
    IsLogicalInductorStream (.const W.limit) v Set.univ P :=
  fun T hT bad => safe T hT ((exploits_iff_limit _ _ _ _).mpr bad)

/-- Any affine payoff nonnegative on the survivors and positive on one
of them has its price eventually bounded away from zero. -/
theorem positive_price (safe : IsLogicalInductorStream W v Set.univ P)
    (q : Portfolio Φ ℚ) (b : ℚ) (hn : ∀ w ∈ W.limit, b ≤ value (v w) q)
    (hp : ∃ w ∈ W.limit, b < value (v w) q) :
    ∃ δ : ℚ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, δ < value (P n) q - b := by
  obtain ⟨w,hw,hs⟩ := hp
  let D := value (v w) q - b
  have pos : 0 < D := sub_pos.mpr hs
  have good := basket (on_limit safe) q b D
  obtain ⟨δ,hd,N,hN⟩ := nonDogmatism_pos good ()
    (wStar := w) (by simpa using hw) (div_self pos.ne')
    (fun _ u hu => div_nonneg (sub_nonneg.mpr (hn u hu)) pos.le) (Set.mem_univ _)
  exact ⟨δ * D,mul_pos hd pos,N,fun n h => (lt_div_iff₀ pos).mp (hN n h)⟩

/-- For each basket, the prices are Cauchy. We need no common bound
across claims and no completion of the rational price field. -/
theorem basket_cauchy (safe : IsLogicalInductorStream W v Set.univ P)
    (liveS : W.limit.Nonempty) (q : Portfolio Φ ℚ) {ε : ℚ} (pos : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, |value (P m) q - value (P n) q| < ε := by
  have good : IsLogicalInductorStream (.const W.limit)
      (fun w (_ : Unit) => value (v w) q) Set.univ (fun n _ => value (P n) q) := by
    simpa only [sub_zero, div_one] using basket (on_limit safe) q 0 1
  have static : IsLogicalInductor W.limit (fun w (_ : Unit) => value (v w) q)
      Set.univ (fun n _ => value (P n) q) := by
    intro T hT bad
    exact good T hT (exploitsStream_of_limit_unbounded
      (by obtain ⟨B,risk⟩ := bad.1; exact ⟨B,fun n w hw => risk w hw n⟩)
      (by simpa using bad.2))
  obtain ⟨lo,hlo⟩ := Finite.bddBelow_range (fun w => value (v w) q)
  obtain ⟨hi,hhi⟩ := Finite.bddAbove_range (fun w => value (v w) q)
  exact belief_cauchy liveS static (fun _ _ _ => Set.mem_univ _) ()
    (fun _ _ _ => Set.mem_univ _) (lo := lo) (hi := hi)
    (fun w _ => hlo (Set.mem_range_self w)) (fun w _ => hhi (Set.mem_range_self w)) pos

variable (law : I → Equation Φ)

/-- The quoted excess of a linear combination is the corresponding
linear combination of excesses. -/
theorem combine_gap (s : Finset I) (c : I → ℚ) (p : Φ → ℚ) :
    value p (combine law s c) - ∑ i ∈ s, c i * (law i).target =
      ∑ i ∈ s, c i * (value p (law i).asset - (law i).target) := by
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  unfold value combine
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_assoc]

/-- Even if all equations are independently approximated on sparse,
unrelated dates, their Cauchy property forces compatibility. -/
theorem separates (W : WorldStream H) (v : H → Φ → ℚ)
    (no : ¬ ∃ μ, Balances (points W.limit) (gap v law) μ) :
    ∃ s : Finset I, s.card ≤ (points W.limit).card ∧
      ∀ P : Market Φ ℚ, IsLogicalInductorStream W v Set.univ P →
        ∃ i ∈ s, ∃ ε : ℚ, 0 < ε ∧ ∃ N, ∀ n ≥ N,
          ε < |value (P n) (law i).asset - (law i).target| := by
  obtain ⟨s,hs,c,nn,w,hw,hpos⟩ := (not_exists_iff _ _).mp no
  refine ⟨s,hs,fun P safe => ?_⟩
  have hw' := mem_points.mp hw
  obtain ⟨δ,hδ,k,hk⟩ := positive_price safe (combine law s c)
    (∑ i ∈ s, c i * (law i).target)
    (fun u hu => sub_nonneg.mp ((combine_gap _ _ _ _).trans_ge (nn u (mem_points.mpr hu))))
    ⟨w,hw',sub_pos.mp ((combine_gap _ _ _ _).trans_gt hpos)⟩
  let A := ∑ i ∈ s, |c i|
  have a : 0 < A + 1 := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _)
    zero_lt_one
  let ε := δ / (A+1)
  have e : 0 < ε := div_pos hδ a
  -- If no individual discrepancy stays away from zero, every discrepancy in
  -- this finite subsystem is small at the same sufficiently late date.
  by_contra! visits
  have near (i : ↥s) : ∃ N, ∀ n ≥ N, |value (P n) (law i).asset - (law i).target| ≤ ε := by
    obtain ⟨N,hN⟩ := basket_cauchy safe ⟨w,hw'⟩ (law i).asset (half_pos e)
    obtain ⟨m,hm,small⟩ := visits i i.property (ε/2) (half_pos e) N
    refine ⟨N,fun n hn => (abs_sub_le _ (value (P m) (law i).asset) _).trans ?_⟩
    linarith [hN n hn m hm]
  choose time ht using near
  obtain ⟨t,h⟩ := Finite.bddAbove_range time
  let n := max k t
  have lower := hk n (le_max_left k t)
  rw [combine_gap] at lower
  apply lower.not_ge
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  calc
    _ ≤ ∑ i ∈ s, |c i| * ε := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ht ⟨i,hi⟩ n
        (le_trans (h (Set.mem_range_self _)) (le_max_right k t))) (abs_nonneg _)
    _ = A * ε := (sum_mul _ _ _).symm
    _ ≤ (A+1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) e.le
    _ = δ := mul_div_cancel₀ _ a.ne'

end Rati.Bridge.RestrictedContext
