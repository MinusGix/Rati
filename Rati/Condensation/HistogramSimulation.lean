/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramKeys

/-!
# Exact statistical reuse of a categorical sample

For randomized archives, any label produced with positive probability
must determine one histogram. For an encoder and decoder tested jointly
on a separating pair the very same decoder works on the closed simplex.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E Y : Type} [Fintype E] [Fintype Y] {n : ℕ}
    {P Q : ProbDist E ℝ} {K : Channel (Sample E n) Y ℝ} {D : Channel Y (Sample E n) ℝ}

def Restores (K : Channel (Sample E n) Y ℝ) (D : Channel Y (Sample E n) ℝ)
    (P : ProbDist E ℝ) : Prop :=
  ((P.iid n).bind K.kernel).bind D.kernel = P.iid n

def Retains (K : Channel (Sample E n) Y ℝ) : Prop :=
  ∀ ⦃w v y⦄, 0 < K w y → 0 < K v y → counts n w = counts n v

theorem Separates.positive (h : Separates P Q) (w : Sample E n) : 0 < P.iid n w := by
  rw [ProbDist.iid_apply]
  exact Finset.prod_pos fun i _ => h.1 (w i)

theorem Separates.retains (h : Separates P Q) (a : Restores K D P)
    (b : Restores K D Q) : Retains K :=
  fun _ _ _ u v => h.2 _ _ _ (Channel.shared_ratio K D h.positive a b u v)

theorem Separates.same_decoder (h : Separates P Q) (a : Restores K D P)
    (b : Restores K D Q) (R : ProbDist E ℝ) : Restores K D R := by
  let T := D.comp K
  rw [Restores,ProbDist.bind_assoc] at a b ⊢
  change (P.iid n).bind T.kernel = _ at a
  change (Q.iid n).bind T.kernel = _ at b
  change (R.iid n).bind T.kernel = _
  ext v
  apply mul_left_cancel₀ (h.positive v).ne'
  calc
    _ = ((P.iid n).bind T.kernel) v * R.iid n v := by
      rw [bind_apply,bind_apply,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases ((T w).nonneg v).eq_or_lt with e|e
      · rw [← e]
        ring
      have eq := h.2 _ _ _ (Channel.stationary_ratio T h.positive a b e)
      simp only [group,eq]
      ring
    _ = _ := by rw [a]

omit [Fintype E]

theorem Retains.read (h : Retains K) :
    ∃ f : Y → E → Fin (n+1), ∀ w y, 0 < K w y → f y = counts n w := by
  classical
  let f y := if e : ∃ w, 0 < K w y then counts n e.choose else 0
  refine ⟨f,fun w y hw => ?_⟩
  have e : ∃ w, 0 < K w y := ⟨w,hw⟩
  exact (dite_eq_left e).trans (h e.choose_spec hw)

theorem retains_det [DecidableEq Y] (s : Sample E n → Y) :
    Retains (Channel.ofDet s) ↔ Function.FactorsThrough (counts n) s := by
  constructor
  · intro h w v e
    exact h (y := s w) (by simp) (by simp [e])
  intro h w v y hw hv
  have g (x : Sample E n) (hx : (0:ℝ) < Channel.ofDet s x y) : y = s x := by
    by_contra ne
    simp [ne] at hx
  exact h ((g w hw).symm.trans (g v hv))

end Rati.Condensation.TwoReader.Histogram
