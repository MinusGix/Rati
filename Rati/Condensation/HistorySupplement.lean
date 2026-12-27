/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HistoryRecord

/-!
# A bound on the entropy of the selected answers

Any prescribed probability accuracy costs only a fixed multiple
of the excess above the limiting line. The constant depends on
the source, the reports and the accuracy.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local
variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {n : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {C τ ε : ℝ}

theorem nonneg_info (μ : Law E) (x : Bool → E → X) : 0 ≤ info μ x := by
  have h := μ.given_le_H (x false) (x true)
  rw [info,joint_reports]
  unfold reports
  rw [given] at h
  linarith only [h]

private theorem absorb {R I D M H A L V : ℝ} (r : 0 < R) (i : 0 ≤ I)
    (v : 0 ≤ V) (m : 0 ≤ M) (a : 0 ≤ A)
    (q : 4 * I * τ ≤ R * ε ^ 2) (l : ε ^ 2 * A ≤ H)
    (b : R * H ≤ (V + A * τ + M * L + A * τ) * I)
    (w : R * L ≤ V * D) :
    H ≤ (1 + (2 * I * (R + M * D)) / R^2) * V := by
  have u : 4 * I * τ * A ≤ R * H := by
    linarith only [mul_le_mul_of_nonneg_right q a,mul_le_mul_of_nonneg_left l r.le]
  have g : R * H ≤ 2 * I * (V + M * L) := by linarith only [u,b]
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  apply le_add_of_nonneg_of_le v
  rw [le_div_iff₀ (sq_pos_of_pos r)]
  linarith only [mul_le_mul_of_nonneg_left g r.le,
    mul_le_mul_of_nonneg_left w (mul_nonneg i m)]

theorem supplement (μ : Law E) (x : Bool → E → X) (r : 0 < singleRate μ x) (e : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {F S : Type} [Fintype F] {n : ℕ} [NeZero n]
      {ν : Law F} {z : F → Fin n → E} (h : ν.Push (μ.iid n) z) (s : F → S) (a : E) {v : ℝ},
      price (words n x) h s ≤ n * v →
      ∃ (T : Type) (_ : Fintype T) (t : F → T),
        ν.given t s ≤ B * (n * v - n * singleRate μ x) ∧
        shift ν z s a ≤ ν.p.expect (fun w => ∑ i, movement ν z s t w i) + n * (3*ε) := by
  have i := nonneg_info μ x
  let τ := singleRate μ x * ε^2 / (4*(info μ x+1))
  have p : 0 < τ := by unfold τ; positivity
  have q : 4 * info μ x * τ ≤ singleRate μ x * ε^2 := by
    have eq : τ * (4*(info μ x+1)) = singleRate μ x * ε^2 :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [eq,p]
  obtain ⟨C,c,j⟩ := short_list e p
  have d := privateSum_nonneg μ x
  refine ⟨1 + (2 * info μ x * (singleRate μ x + C * privateSum μ x)) /
    (singleRate μ x)^2,by positivity,fun {F S} _ {n} _ {ν z} h s a {v} g => ?_⟩
  obtain ⟨b,A,l,w,k⟩ := j ν z x s a
  let t := atSet b A
  refine ⟨A → Bool,inferInstance,t,?_,k⟩
  let L := historyLoss ν z (x false) s + historyLoss ν z (x true) s
  have u : 0 ≤ n * v - n * singleRate μ x :=
    sub_nonneg.mpr ((tensor_lower x h s).trans
      ((tension_le_price _ h s).trans g))
  have a1 : singleRate μ x * L ≤ (n * v - n * singleRate μ x) * privateSum μ x := by
    have m := history_loss x h s false g
    have n' := history_loss x h s true g
    simp only [Bool.not_true,Bool.not_false] at m n'
    unfold L privateSum
    linarith only [m,n']
  have a2 := supplement_price x h s t (NeZero.pos _)
  refine absorb r i u c.le (Nat.cast_nonneg _) q l (a2.trans ?_) a1
  apply mul_le_mul_of_nonneg_right _ i
  unfold L
  linarith only [g,w false,w true]

end Rati.Condensation.TwoReader.Experiment
