/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CommonDecisions
import Rati.Condensation.FractionRefinement

/-!
# Uniform exclusion at a positive inspection fraction

At the optimal price a positive fraction forces the target to be
the common part up to decision equivalence. When this part has no
entropy, even the extra randomness of the output is excluded.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G} {p : G → E} {t : G → D}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}
open Filter
variable {τ : ℝ}

/-- The largest of three necessary per-position costs when the
source is perfect. -/
def commonLoss (μ : Law E) (x : Bool → E → X) (ρ : Law G) (p : G → E) (t : G → D) :=
  let j := part x Finset.univ
  max (ρ.given (j ∘ p) t)
    (max ((μ.given id j - ρ.given p t) / 2) (if info μ x = 0 then ρ.H t / 2 else 0))

theorem commonLoss_nonpos_iff (a : HasPerfect x μ) (g : ρ.Push μ p) :
    commonLoss μ x ρ p t ≤ 0 ↔
      directPrice μ x (g.observe t) = 0 ∧
      (info μ x = 0 → entropy ((g.observe t).marginal μ.p) = 0) := by
  rw [commonLoss,direct_zero_iff,fact_decisions _ g,label_entropy]
  let j := part x Finset.univ
  simp only [max_le_iff]
  have k := ρ.given_nonneg (j ∘ p) t
  have v := ρ.H_nonneg t
  constructor
  · rintro ⟨u,b,c⟩
    refine ⟨⟨a,u.antisymm k,by linarith only [b]⟩,fun h => ?_⟩
    rw [ite_eq_left h] at c
    linarith only [c,v]
  rintro ⟨⟨_,u,b⟩,d⟩
  refine ⟨u.le,by linarith only [b],?_⟩
  split
  · rename_i h
    rw [d h,zero_div]
  exact le_rfl

theorem ExactCodeOn.common_loss (a : HasPerfect x μ) {h : ν.Push (μ.iid n) z}
    (g : ρ.Push μ p) (u : ExactCodeOn h y (g.observe t) r v) (k : r ≤ n)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    r * commonLoss μ x ρ p t ≤ n * v := by
  obtain ⟨c,b,l⟩ := u.common g k f same
  rw [perfect_information a,sub_self,mul_zero,add_zero] at b
  simp only [commonLoss,mul_max_of_nonneg _ _ (Nat.cast_nonneg r),max_le_iff]
  refine ⟨c,by linarith only [b],?_⟩
  split
  · rename_i e
    rw [e,mul_zero,add_zero] at l
    linarith only [l]
  rw [mul_zero]
  exact (mul_nonneg (Nat.cast_nonneg _) (ρ.given_nonneg _ _)).trans c

theorem fraction_gap (u : 0 < τ)
    (no : ¬ (directPrice μ x K = 0 ∧ (info μ x = 0 → entropy (K.marginal μ.p) = 0))) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n → n * τ ≤ r →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        {h : ν.Push (μ.iid n) z} {y : Bool → F → Y} {v : ℝ},
      (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
      info ν y ≤ info (μ.iid n) (words n x) → ExactCodeOn h y K r v →
      singleRate μ x + c ≤ v := by
  by_cases a : HasPerfect x μ
  · obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
    have d := lt_of_not_ge (mt (commonLoss_nonpos_iff a g).mp no)
    refine ⟨τ * commonLoss μ x ρ p t,mul_pos u d,fun {n r} l k b
      {F Y} _ {ν z h y v} f s w => ?_⟩
    rw [(singleRate_zero_iff μ x).mpr a,zero_add]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < n) : 0 < (n:ℝ))
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right b d.le).trans (w.common_loss a g k f s)
  obtain ⟨c,d,b⟩ := fraction_refined a u
  refine ⟨c,d,fun {n r} l k t {F Y} _ {ν z h y v} f s w => ?_⟩
  obtain ⟨A,Q,H,_,ρ,u',j,i,p,f',g',m,o⟩ := w.independentCode (by omega) f s
  exact le_of_mul_le_mul_left ((b l k t p f' g' m).trans o)
    (Nat.cast_pos.mpr (by omega : 0 < n))

end Rati.Condensation.TwoReader.Experiment
