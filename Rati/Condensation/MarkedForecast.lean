/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MarkedLaw

/-!
# Paying for the two forecasts by an additive majorant

The mistake count can be highly nonlocal. It suffices to upper
bound its conditional mean by a sum of letter scores. Then the
trimmed law integrates the bound exactly by its singleton tests.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Marked
open Real Set Rati.Learning

variable {E F U H : Type} [Fintype E] [Fintype U] [Fintype H] {n r : ℕ}
    {κ : Law U} {ν : Law H} {R : F → U → Law E} {P : F → Law E}
    {y : Fin n → F} {η : ℝ}
    {a : (Fin n → Letter U E) → ℝ} {d : (Fin n → Letter U E) → H → ℝ}
    {x : Bool → E → Bool} {μ : Law E} {B p : ℝ}
    {b : ((Fin n → U) × H) → Fin n → Bool} {g : Bool → F → Letter U E → ℝ}

private theorem budget (s : Scale n r η) (m : Normalized (joint κ R ∘ y) r η a)
    (t : ∀ j i, (joint κ R i).p.expect (g j i) = p)
    (l : ∀ w, 0 < a w → ∀ j,
      ν.p.expect (fun h => d w h * errors (x j) (b (marks w, h)) (states w)) ≤
        ∑ i, g j (y i) (w i)) (j : Bool) :
    (draws κ ν n).eval (risk (x j) b (weights R y a d)) ≤ n * p := by
  let f := fun w h => errors (x j) (b (marks w, h)) (states w)
  let v := tensor (joint κ R ∘ y)
  refine (evaluate κ ν R y a d f).trans_le ?_
  have h (w) : a w * ν.p.expect (fun h => d w h * f w h) ≤ a w * ∑ i, g j (y i) (w i) := by
    rcases (m.1 w).1.1.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (l w e j) e.le
  refine (v.p.expect_mono h).trans_eq ?_
  have e (i : Fin n) : v.p.expect (fun w => a w * g j (y i) (w i)) = p := by
    have u : Uses {i} (fun w : Fin n → Letter U E => g j (y i) (w i)) :=
      fun _ _ e => congrArg _ (e i (Finset.mem_singleton_self _))
    have k := m.2 (by simpa using s.positive : ({i} : Finset (Fin n)).card ≤ r) _ u
    rw [show p = _ from (t j (y i)).symm]
    refine Eq.trans ?_ (expect_letter (joint κ R ∘ y) i (g j (y i)))
    simpa only [v,ProbDist.expect,mul_assoc] using k
  simp only [Finset.mul_sum,← v.sum_expect,e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]

theorem forecasts (s : Scale n r η) (h : p ∈ Ioo (0 : ℝ) (1 / 2))
    (j : ∀ i, Mixture κ (R i) (P i)) (m : Normalized (joint κ R ∘ y) r η a)
    (o : 0 ≤ B) (k : ∀ w, 0 < a w → ν.p.expect (d w) = 1)
    (cap : ∀ w, 0 < a w → ∀ t, 2 * raw R y (marks w) (states w) * d w t ∈
      Icc 0 (B * (μ.iid n).p (states w)))
    (t : ∀ j i, (joint κ R i).p.expect (g j i) = p)
    (l : ∀ w, 0 < a w → ∀ j,
      ν.p.expect (fun h => d w h * errors (x j) (b (marks w, h)) (states w)) ≤
        ∑ i, g j (y i) (w i)) :
    ∃ v, Forecasts μ P x r η B (n * binEntropy p + forecastCost (Fintype.card E) n r) y v := by
  obtain ⟨agree,dom⟩ := projected j m k
  refine sparse_forecasts h ?_ agree (budget s m t l) dom
  rintro ⟨u,t⟩ z
  let w := merge u z
  change raw R y u z * a w * d w t ∈ _
  rcases (m.1 w).1.1.eq_or_lt with e|e
  · rw [← e,mul_zero,zero_mul]
    exact ⟨le_rfl,mul_nonneg o ((μ.iid n).p.nonneg _)⟩
  have c : 2 * raw R y u z * d w t ∈ Icc 0 (B * (μ.iid n).p z) := cap w e t
  rw [mul_comm _ (a w),mul_assoc]
  rw [mul_assoc] at c
  have nn := nonneg_of_mul_nonneg_right c.1 zero_lt_two
  exact ⟨mul_nonneg e.le nn,(mul_le_mul_of_nonneg_right (m.1 w).1.2 nn).trans c.2⟩

end Rati.Condensation.Law.Marginal.Marked
