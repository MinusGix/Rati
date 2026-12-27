/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteExperiment
import Rati.Condensation.SignalBounds
import Rati.Condensation.RefinedCode

/-!
# An all-length characterization of the cost and error region
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter

variable {E D X : Type} [Fintype E] [Fintype D]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {v a m : ℝ}

def allowance (N d n : ℕ) (m : ℝ) := √(leakage N d / (n * m))

theorem allowance_bound (n : ℕ) [NeZero n] {N d : ℕ}
    (p : 0 < m) (a : ∀ i, m ≤ 2 * μ.p i) (i : E) :
    leakage N d ≤ n * (2 * μ.p i * allowance N d n m ^ 2) := by
  have h : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a i) h.le)
    (sq_nonneg _))
  rw [← div_le_iff₀' (mul_pos h p)]
  unfold allowance
  rcases le_total (leakage N d / (n * m)) 0 with l | l
  · exact l.trans (sq_nonneg _)
  exact (sq_sqrt l).ge

variable [Nonempty D]

theorem of_penalty (h : ∀ n : ℕ, ∀ [NeZero n],
    Region μ x K (v + penalty (Fintype.card E) (Fintype.card D) n / n) a) :
    Region μ x K v a := by
  apply of_approx
  intro ε e
  obtain ⟨n,s,r⟩ := ((eventually_gt_atTop 0).and
    (penalty_small _ (Fintype.card D) (Fintype.card_pos_iff.mpr μ.nonempty) e)).exists
  have : NeZero n := ⟨s.ne'⟩
  refine (h n).mono (add_le_add le_rfl ?_) (le_add_of_nonneg_right e.le)
  rw [div_le_iff₀ (Nat.cast_pos.mpr s),mul_comm ε]
  exact r.le

/-- No existential cutoff. Replace m by any positive lower
bound on twice the smallest source mass. -/
theorem quantitative_iff (b : 0 < m) (p : ∀ i, m ≤ 2 * μ.p i) :
    Region μ x K v a ↔ ∀ n : ℕ, ∀ [NeZero n],
      Code μ x K n (v + penalty (Fintype.card E) (Fintype.card D) n / n) a
        (a + allowance (Fintype.card E) (Fintype.card D) n m) := by
  constructor
  · intro r n _
    exact r.finite n (sqrt_nonneg _) (allowance_bound n b p)
  exact fun h => of_penalty fun n _ => Code.region (h n)

theorem Region.finite_masks (r : Region μ x K v a)
    (n : ℕ) [NeZero n] {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V)
    (b : 0 < m) (p : ∀ i, m ≤ 2 * μ.p i) :
    CodeOn ((μ.iid n).prod_fst (α.prod β)) (masked (words n x)) K
      (v + penalty (Fintype.card E) (Fintype.card D) n / n) a
      (a + allowance (Fintype.card E) (Fintype.card D) n m) :=
  Code.refine ((quantitative_iff b p).mp r n) _ (fun _ _ _ e => congrArg Prod.fst e)
    (info_masked _ _ _ _).le

theorem quantitative_masks_iff {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n)) (b : 0 < m) (p : ∀ i, m ≤ 2 * μ.p i) :
    Region μ x K v a ↔ ∀ n : ℕ, ∀ [NeZero n],
      CodeOn ((μ.iid n).prod_fst ((α n).prod (β n))) (masked (words n x)) K
        (v + penalty (Fintype.card E) (Fintype.card D) n / n) a
        (a + allowance (Fintype.card E) (Fintype.card D) n m) := by
  refine ⟨fun r n _ => r.finite_masks n (α n) (β n) b p,fun h => of_penalty fun n _ => ?_⟩
  exact CodeOn.region (h n) (fun _ _ _ e => congrArg Prod.fst e)
    (info_masked _ _ _ _).le (masked_gain _ _ _ _)

end Rati.Condensation.TwoReader.Experiment
