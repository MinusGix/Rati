/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ActiveProbing

/-!
# Finite experiments with feedback

A plan specifies a probe at each position of a record. Its causality
condition allows the probe to use only earlier observations. The
likelihood is the product of the chosen conditional probabilities.
Splitting the record at its first observation recovers adaptiveChannel.
-/

namespace Rati.Learning

/-- A deterministic feedback policy with a finite horizon. Two records
with the same strict prefix induce the same next probe. -/
@[ext] structure FeedbackPlan (n : ℕ) (Y A : Type*) where
  select : (Fin n → Y) → Fin n → A
  causal : ∀ (x y : Fin n → Y) (i : Fin n), (∀ j < i, x j = y j) → select x i = select y i

namespace FeedbackPlan

variable {n : ℕ} {Y A Θ R : Type*}

/-- A fixed sequence of probes, independent of the observations. -/
def fixed (d : Fin n → A) : FeedbackPlan n Y A :=
  ⟨fun _ => d, fun _ _ _ _ => rfl⟩

/-- After a first observation, the remaining experiments are another
feedback plan. -/
def after (P : FeedbackPlan (n + 1) Y A) (b : Y) : FeedbackPlan n Y A where
  select x i := P.select (Fin.cons b x) i.succ
  causal x y i h := by
    apply P.causal
    intro j hj
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using h j (Fin.succ_lt_succ_iff.mp hj)

variable [Nonempty Y]

/-- All complete records agree about the first probe. -/
theorem first (P : FeedbackPlan (n + 1) Y A) : ∃ a, ∀ x, P.select x 0 = a := by
  obtain ⟨b⟩ := ‹Nonempty Y›
  exact ⟨P.select (fun _ => b) 0, fun x => P.causal x _ 0 fun i hi => (Fin.not_lt_zero i hi).elim⟩

variable [Fintype Y] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
/-- Normalization by induction on the horizon. The transcript summands
can use different lists of probes. -/
theorem sum_prod (P : FeedbackPlan n Y A) (K : A → ProbDist Y R) :
    ∑ x : Fin n → Y, ∏ i, K (P.select x i) (x i) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := P.first
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Y)).sum_comp, Fintype.sum_prod_type]
    refine Eq.trans ?_ (K a).sum_eq_one
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, ha, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum]
    change K a b * (∑ x : Fin n → Y, ∏ i, K ((P.after b).select x i) (x i)) = _
    rw [ih, mul_one]

/-- The full transcript as a channel out of the unknown parameter. -/
def channel (P : FeedbackPlan n Y A) (K : A → Channel Θ Y R) : Channel Θ (Fin n → Y) R where
  kernel θ :=
    { prob := fun x => ∏ i, K (P.select x i) θ (x i)
      nonneg := fun x => Finset.prod_nonneg fun i _ => (K (P.select x i) θ).nonneg (x i)
      sum_eq_one := P.sum_prod fun a => K a θ }

@[simp] theorem channel_apply (P : FeedbackPlan n Y A) (K : A → Channel Θ Y R)
    (θ : Θ) (x : Fin n → Y) :
    P.channel K θ x = ∏ i, K (P.select x i) θ (x i) := rfl

theorem channel_fixed (d : Fin n → A) (K : A → Channel Θ Y R) :
    (fixed d).channel K = Channel.piProd (Yf := fun _ : Fin n => Y) (fun i => K (d i)) := rfl

theorem channel_cons (P : FeedbackPlan (n + 1) Y A) (K : A → Channel Θ Y R)
    {a : A} (h : ∀ x, P.select x 0 = a) (θ : Θ) (b : Y) (x : Fin n → Y) :
    P.channel K θ (Fin.cons b x) =
      adaptiveChannel (K a) (fun y => (P.after y).channel K) θ (b,x) := by
  rw [channel_apply, Fin.prod_univ_succ, h, Fin.cons_zero, adaptiveChannel_apply, channel_apply]
  simp only [Fin.cons_succ, after]

/-- Evaluate an arbitrary statistic by first sampling the initial
observation, then using the induced continuation. -/
theorem expect_cons (P : FeedbackPlan (n + 1) Y A) (K : A → Channel Θ Y R)
    {a : A} (h : ∀ x, P.select x 0 = a) (θ : Θ) (g : (Fin (n + 1) → Y) → R) :
    (P.channel K θ).expect g = (K a θ).expect fun b =>
      ((P.after b).channel K θ).expect fun x => g (Fin.cons b x) := by
  rw [ProbDist.expect, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Y)).sum_comp,
    Fintype.sum_prod_type, ProbDist.expect]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ProbDist.expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.consEquiv_apply, P.channel_cons K h, adaptiveChannel_apply, mul_assoc]

end FeedbackPlan
end Rati.Learning
