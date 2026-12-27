/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorValue
import Rati.Condensation.PosteriorMean
import Rati.Condensation.DivergenceRefinement
import Rati.Condensation.RootMeanSquare

/-!
# Comparing experiments by interpolating values on reference posteriors

If every bounded score on a family of reference posteriors can be
represented by the mean of one bounded state function, its average
over a reference experiment depends only on the prior. For another
experiment we pay for the distance to the nearest reference posterior.
No matching of output labels or lower bounds on their masses are needed.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Rati.Math Local

variable {E B F G S T A : Type} [Fintype E] [Fintype F] [Fintype G]
    [Fintype S] [Fintype T] [Fintype A] [Nonempty A] {μ : Law E} {ν : Law F} {ρ : Law G}
    {z : F → E} {y : G → E} {s : F → S} {t : G → T} {P : B → Law E} {L M : ℝ}

/-- Bounded interpolation by the expectation of a state function. -/
def Interpolates (P : B → Law E) (L M : ℝ) : Prop :=
  ∀ v : B → ℝ, (∀ b, v b ∈ Icc 0 L) →
    ∃ f : E → ℝ, (∀ x, |f x| ≤ M) ∧ ∀ b, (P b).p.expect f = v b

private theorem value_range (μ : Law E) {u : E → A → ℝ}
    (l : ∀ x a, u x a / μ.p x ∈ Icc 0 L) (q : ProbDist E ℝ) :
    μ.posteriorValue u q.prob ∈ Icc 0 L := by
  unfold posteriorValue
  obtain ⟨a,e⟩ := finMax_exists (fun a => ∑ x, q x * (u x a / μ.p x))
  rw [e]
  exact ⟨Marginal.expect_nonnegative q (fun x => (l x a).1),
    (q.expect_mono (fun x => (l x a).2)).trans_eq (q.expect_const L)⟩

private theorem value_bound (μ : Law E) {u : E → A → ℝ}
    (l : ∀ x a, u x a / μ.p x ∈ Icc 0 L) {f : E → ℝ} (m : ∀ x, |f x| ≤ M)
    (q r : ProbDist E ℝ) (e : r.expect f = μ.posteriorValue u r.prob) :
    |μ.posteriorValue u q.prob - q.expect f| ≤ (L + 2*M) * tvDist q r := by
  have k (a : A) := abs_expect_sub_le_tvDist_of_bounds q r (fun x => u x a / μ.p x)
    (fun x => (l x a).1) (fun x => (l x a).2)
  have v : |μ.posteriorValue u q.prob - μ.posteriorValue u r.prob| ≤
      (L - 0) * tvDist q r := abs_finMax_sub_le k
  have w := abs_expect_sub_le_tvDist_of_bounds q r f
    (fun x => (abs_le.mp (m x)).1) (fun x => (abs_le.mp (m x)).2)
  refine (abs_sub_le _ (μ.posteriorValue u r.prob) _).trans ?_
  rw [← e] at v ⊢
  rw [abs_sub_comm (r.expect f)]
  exact (add_le_add v w).trans_eq (by ring)

private theorem gap_eq (h : ν.Push μ z) (s : F → S) (u : E → A → ℝ) (f : E → ℝ) :
    (h.observe s).optimum u - μ.p.expect f = ν.p.expect (fun v =>
      μ.posteriorValue u (atMessage ν z s v).prob - (atMessage ν z s v).expect f) := by
  rw [h.observe_optimum,ProbDist.expect_sub]
  exact congrArg (_ - ·) (((ν.posterior_score z s f).trans (h.expect f)).symm)

theorem Interpolates.gap_sq (i : Interpolates P L M)
    {h : ν.Push μ z} {g : ρ.Push μ y}
    (e : ∀ v, ∃ b, ν.posterior z s (s v) = (P b).p.prob)
    {u : E → A → ℝ} (l : ∀ x a, u x a / μ.p x ∈ Icc 0 L)
    {d : (E → ℝ) → ℝ} (r : ∀ q : ProbDist E ℝ, ∃ b, tvDist q (P b).p ^ 2 ≤ d q.prob) :
    ((g.observe t).optimum u - (h.observe s).optimum u)^2 ≤
      (L + 2*M)^2 * μ.posteriorMean (g.observe t) d := by
  obtain ⟨f,m,a⟩ := i _ fun b => value_range μ l (P b).p
  have w : (h.observe s).optimum u = μ.p.expect f := by
    rw [← sub_eq_zero,gap_eq]
    refine (ν.p.expect_congr (g := fun _ => 0) ?_).trans (ν.p.expect_const _)
    intro v
    obtain ⟨b,hb⟩ := e v
    have p : atMessage ν z s v = (P b).p := ProbDist.ext hb
    rw [p,← a b,sub_self]
  rw [w,gap_eq,g.posteriorMean]
  let Y := fun v => atMessage ρ y t v
  let X := fun v => μ.posteriorValue u (Y v).prob - (Y v).expect f
  have k (v) : X v ^ 2 ≤ (L + 2*M)^2 * d (Y v).prob := by
    obtain ⟨b,hb⟩ := r (Y v)
    have c := value_bound μ l m (Y v) (P b).p (a b)
    refine (sq_le_sq.mpr (c.trans (le_abs_self _))).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have b := Marginal.expect_cs (v := X) (g := fun _ => 1) (f := fun v => X v ^ 2) ρ.p
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) (fun _ => (mul_one _).symm.le)
  rw [ProbDist.expect_const,mul_one] at b
  exact b.trans ((ρ.p.expect_mono k).trans_eq (ρ.p.expect_const_mul _ _))

/-- The prior in the decision problem may differ from the full-support
prior used for interpolation. The factor `L` accommodates this change. -/
theorem Interpolates.deficiency_sq [Nonempty E] [Nonempty S] [Nonempty T]
    (i : Interpolates P L M)
    {h : ν.Push μ z} (l : ∀ x, 1 ≤ L * μ.p x)
    (e : ∀ v, ∃ b, ν.posterior z s (s v) = (P b).p.prob)
    {d : (E → ℝ) → ℝ} (r : ∀ q : ProbDist E ℝ, ∃ b, tvDist q (P b).p ^ 2 ≤ d q.prob)
    (K : Channel E T ℝ) :
    let c := (L + 2*M)^2 * μ.posteriorMean K d
    (h.observe s).deficiency K ^ 2 ≤ c ∧ K.deficiency (h.observe s) ^ 2 ≤ c := by
  obtain ⟨G,_,ρ,y,t,g,rfl⟩ := μ.realize_channel K
  have a {D : Type} [Fintype D] [Nonempty D] (prior : ProbDist E ℝ) (u : E → D → ℝ)
      (m : Channel.UnitPayoff u) :
      ((g.observe t).bayesValue prior u - (h.observe s).bayesValue prior u) ^ 2 ≤
        (L + 2*M)^2 * μ.posteriorMean (g.observe t) d := by
    refine i.gap_sq (g := g) (h := h) (u := Channel.weighted prior u) e (fun x b => ?_) r
    exact ⟨div_nonneg (mul_nonneg (prior.nonneg x) (m x b).1) (μ.pos x).le,
      (div_le_iff₀ (μ.pos x)).mpr ((mul_le_mul (prior.le_one x) (m x b).2
        (m x b).1 zero_le_one).trans ((one_mul _).trans_le (l x)))⟩
  obtain ⟨prior,u,m,w⟩ := (Channel.worst_problem (h.observe s) (g.observe t)).1
  obtain ⟨κ,v,b,j⟩ := (Channel.worst_problem (g.observe t) (h.observe s)).1
  rw [w,j,sub_sq_comm ((h.observe s).bayesValue κ v)]
  exact ⟨a prior u m,a κ v b⟩

end Rati.Condensation.Law
