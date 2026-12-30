/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.DemandSignal
import Rati.LogicalInduction.EpisodicInfraRL

/-!
# Validating the value of acquisition on held-out workload groups

Condition on training. Freeze a finite menu of policies, their validation
statistics, error allowances and variance bounds before drawing the panel.
The panel may then select a policy and test whether to pay for it. Compare
the resulting deployment expectation to the best fixed action from the
same menu of actions, including the option to pass.

Each contrast pairs a policy and a fixed action on the same group. A group
may contain dependent attempts. Only the i.i.d. specialization requires
independent sampling across groups. The bound controls the probability of
making a false purchase over repeated panels, even with selection. It
does not condition on purchasing or guarantee gains on individual groups.
-/

namespace Rati.Bridge.AcquisitionValidation

open Rati.Learning Rati.Math Rati.Bridge.DemandSignal
open Rati.LogicalInduction.ContextualBanditLI (rat_markov_ineq)
open Rati.LogicalInduction.EpisodicInfraRL (iidProb iidProb_nonneg iidProb_sum_one
  iidProb_expect_coord empMean empMean_l2_exact_rat)

variable {Ω X C S A : Type} [Fintype Ω] [Fintype X] [Fintype C] [Fintype A] [Nonempty A]

section Probability

variable (ν : ProbDist Ω ℚ)

def probability (event : Ω → Prop) [DecidablePred event] := ∑ ω with event ω, ν ω

theorem probability_mono {p q : Ω → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ ω, p ω → q ω) : probability ν p ≤ probability ν q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun ω _ => h ω)
    fun ω _ _ => ν.nonneg ω

def variance (f : Ω → ℚ) := ν.expect fun ω => (f ω - ν.expect f) ^ 2

private theorem expect_sum {I : Type} [Fintype I] (f : I → Ω → ℚ) :
    ν.expect (fun ω => ∑ i, f i ω) = ∑ i, ν.expect (f i) := by
  simp only [ProbDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- For heterogeneous groups, apply this to each policy-action pair.
Include fixed weights in the group contributions. Nonpositive covariance
suffices, so uncorrelated contributions need no product-law assumption. -/
theorem variance_sum_le {I : Type} [Fintype I] (f : I → Ω → ℚ)
    (cross : ∀ i j, i ≠ j →
      ν.expect (fun ω => (f i ω - ν.expect (f i)) * (f j ω - ν.expect (f j))) ≤ 0) :
    variance ν (fun ω => ∑ i, f i ω) ≤ ∑ i, variance ν (f i) := by
  classical
  let d (i : I) (ω : Ω) := f i ω - ν.expect (f i)
  have expand (ω : Ω) :
      ((∑ i, f i ω) - ν.expect (fun s => ∑ i, f i s)) ^ 2 = ∑ i, ∑ j, d i ω * d j ω := by
    rw [expect_sum, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  unfold variance
  simp_rw [expand]
  rw [expect_sum ν (fun i ω => ∑ j, d i ω * d j ω)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expect_sum ν (fun j ω => d i ω * d j ω)]
  refine le_trans (b := ∑ j, if i = j then variance ν (f i) else 0)
    (Finset.sum_le_sum fun j _ => ?_) (by simp [variance])
  split
  · subst j
    simp [variance, d, sq]
  · exact cross i j ‹i ≠ j›

/-- One-sided Chebyshev (Cantelli) in rational arithmetic. Only positive
errors can make validation overstate the value of a purchase. -/
theorem cantelli (f : Ω → ℚ) {v ε : ℚ} (bound : variance ν f ≤ v) (pos : 0 < ε) :
    probability ν (fun ω => ε ≤ f ω - ν.expect f) ≤ v / (v + ε ^ 2) := by
  let d (ω : Ω) := f ω - ν.expect f
  have zero : ν.expect d = 0 := by simp [d, ν.expect_sub]
  have hv : 0 ≤ v := le_trans (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (ν.nonneg ω) (sq_nonneg _)) bound
  have ht : 0 < v + ε ^ 2 := add_pos_of_nonneg_of_pos hv (sq_pos_of_pos pos)
  let z (ω : Ω) := (v + ε * d ω) ^ 2
  have moment : ν.expect z ≤ v * (v + ε ^ 2) := by
    calc
      ν.expect z = ν.expect (fun ω => v ^ 2 + (2 * v * ε) * d ω + ε ^ 2 * (d ω) ^ 2) :=
        ν.expect_congr fun ω => by unfold z; ring
      _ = v ^ 2 + ε ^ 2 * variance ν f := by
        rw [ν.expect_add, ν.expect_add, ν.expect_const, ν.expect_const_mul, zero,
          mul_zero, add_zero, ν.expect_const_mul]
        rfl
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left bound (sq_nonneg ε)]
  calc
    _ ≤ probability ν (fun ω => (v + ε ^ 2) ^ 2 ≤ z ω) := by
      refine probability_mono ν fun ω h => ?_
      exact pow_le_pow_left₀ ht.le (add_le_add_right (by
        rw [sq]; exact mul_le_mul_of_nonneg_left h pos.le) _) 2
    _ ≤ ν.expect z / (v + ε ^ 2) ^ 2 :=
      rat_markov_ineq ν.nonneg (fun ω => sq_nonneg _) (sq_pos_of_pos ht)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos ht) ht, sq (v + ε ^ 2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right moment ht.le

private theorem cover (event : Ω → Prop) [DecidablePred event]
    (bad : C → Ω → Prop) [∀ c, DecidablePred (bad c)]
    (witness : ∀ ω, event ω → ∃ c, bad c ω) :
    probability ν event ≤ ∑ c, probability ν (bad c) := by
  simp only [probability, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  have nn (c : C) (_ : c ∈ Finset.univ) : 0 ≤ if bad c ω then ν ω else 0 :=
    by split <;> first | exact ν.nonneg ω | exact le_rfl
  split
  · rename_i h
    obtain ⟨c, hc⟩ := witness ω h
    simpa only [ite_eq_left hc] using Finset.single_le_sum nn (Finset.mem_univ c)
  · exact Finset.sum_nonneg nn

end Probability

/-- Paired utility before the additional price of acquiring the signal. -/
def contrast (u : X → A → ℚ) (signal : X → S) (d : S → A) (a : A) (x : X) :=
  u x (d (signal x)) - u x a

/-- Lower confidence bound on a candidate's deployment premium. Subtract
a one-sided shift allowance per comparator and a sampling radius. -/
def lower (report : C → A → Ω → ℚ) (shift : C → A → ℚ) (radius : C → ℚ) (c : C) (ω : Ω) :=
  finMin (fun a => report c a ω - shift c a) - radius c

variable (μ : ProbDist X ℚ) (u : X → A → ℚ) (signal : X → S) (policy : C → S → A)

/-- Simultaneous guarantee for arbitrary panel statistics. Policies may
share samples. The union bound runs over policies alone because failure
against the best fixed action implies failure against a single population
maximizer chosen independently of validation. -/
theorem simultaneous (ν : ProbDist Ω ℚ) (report : C → A → Ω → ℚ)
    (shift : C → A → ℚ) (radius v : C → ℚ)
    (bias : ∀ c a, ν.expect (report c a) ≤
      μ.expect (contrast u signal (policy c) a) + shift c a)
    (bound : ∀ c a, variance ν (report c a) ≤ v c) (pos : ∀ c, 0 < radius c) :
    probability ν (fun ω => ∃ c, payoff μ u signal (policy c) - blind μ u ≤
      lower report shift radius c ω) ≤ ∑ c, v c / (v c + radius c ^ 2) := by
  obtain ⟨a, best⟩ := finMax_exists fun a => μ.expect fun x => u x a
  refine le_trans (cover ν _ (fun c ω => radius c ≤ report c a ω - ν.expect (report c a)) ?_)
    (Finset.sum_le_sum fun c _ => cantelli ν _ (bound c a) (pos c))
  rintro ω ⟨c, high⟩
  refine ⟨c, ?_⟩
  have h := bias c a
  unfold contrast at h
  rw [μ.expect_sub] at h
  unfold payoff blind lower at high
  rw [best] at high
  linarith [finMin_le (fun b => report c b ω - shift c b) a]

section IID

/-- A panel of n independent groups from validation law ρ. -/
def panel (ρ : ProbDist X ℚ) (n : ℕ) : ProbDist (Fin n → X) ℚ :=
  ⟨iidProb ρ n, iidProb_nonneg ρ.nonneg n, iidProb_sum_one ρ.sum_eq_one n⟩

variable {n : ℕ}

theorem panel_mean (ρ : ProbDist X ℚ) (f : X → ℚ) (hn : 0 < n) :
    (panel ρ n).expect (empMean f) = ρ.expect f := by
  unfold ProbDist.expect panel empMean
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [iidProb_expect_coord ρ.sum_eq_one _ f]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem panel_variance (ρ : ProbDist X ℚ) (f : X → ℚ) (hn : 0 < n) :
    variance (panel ρ n) (empMean f) = variance ρ f / n := by
  unfold variance
  rw [panel_mean ρ f hn]
  exact empMean_l2_exact_rat ρ.sum_eq_one f hn

/-- Each policy is compared with each fixed plan on the same validation
groups. Only the group count contributes to the sample size. -/
def paired (c : C) (a : A) (xs : Fin n → X) :=
  empMean (contrast u signal (policy c) a) xs

/-- The price and choice may both depend on the entire validation panel.
Buy only if the reported lower bound covers the price. A tie with the best
fixed action after paying counts as a false purchase. The allowances are
external upper bounds on population shifts and single-group variances. -/
theorem iid_false_purchase (ρ : ProbDist X ℚ) (hn : 0 < n)
    (shift : C → A → ℚ) (radius v : C → ℚ)
    (bias : ∀ c a, ρ.expect (contrast u signal (policy c) a) ≤
      μ.expect (contrast u signal (policy c) a) + shift c a)
    (bound : ∀ c a, variance ρ (contrast u signal (policy c) a) ≤ v c)
    (pos : ∀ c, 0 < radius c)
    (pick : (Fin n → X) → C) (price : (Fin n → X) → ℚ) :
    probability (panel ρ n) (fun xs =>
      price xs ≤ lower (paired u signal policy) shift radius (pick xs) xs ∧
      payoff μ u signal (policy (pick xs)) - price xs ≤ blind μ u) ≤
      ∑ c, v c / (v c + n * radius c ^ 2) := by
  have h := simultaneous μ u signal policy (panel ρ n) (paired u signal policy)
    shift radius (fun c => v c / n)
    (fun c a => by unfold paired; rw [panel_mean ρ _ hn]; exact bias c a)
    (fun c a => by
      unfold paired
      rw [panel_variance ρ _ hn]
      exact div_le_div_of_nonneg_right (bound c a) (Nat.cast_nonneg _)) pos
  refine le_trans ?_ (le_trans h ?_)
  · apply probability_mono
    rintro xs ⟨paid, loss⟩
    exact ⟨pick xs, (sub_le_comm.mp loss).trans paid⟩
  · refine le_of_eq (Finset.sum_congr rfl fun c _ => ?_)
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [div_add' _ _ _ hn', div_div_div_cancel_right₀ hn', mul_comm (radius c ^ 2)]

end IID

end Rati.Bridge.AcquisitionValidation
