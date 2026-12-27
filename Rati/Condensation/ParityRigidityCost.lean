/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRigidityTree
import Rati.Condensation.ParityOrderLogGap

/-!
# Logarithmic overhead for every message

At fixed noise the excess above the asymptotic total pays for
the support defect and for entropy that the message hides from
the joint state. The likelihood bound charges their sum.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Rigidity
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order

open Relative

variable (p : Noise) {F S Y : Type} [Fintype F] {n : ℕ} {C : ℝ}
    {ν : Law F} {z : F → Fin n → State} {s : F → S} {y : Bool → F → Y}

open Shell

/-- The two charges share one budget even when the reports are refined. -/
theorem joint_cost (h : ν.Push ((square p).iid n) z)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) (s : F → S) :
    whole p ν z s Finset.univ + (1 - price p) * ν.given s z ≤
      objective ν y s - n * binaryRate p.p := by
  let x := fun i => words n read i ∘ z
  have a : ν.given s z ≤ hiddenEntropy ν x s :=
    ν.given_le s (fun _ _ e => congrArg (reports (words n read)) e)
  have b := a.trans (hidden_budget ν x s f (g.trans_eq (info_pull h _).symm))
  have t : residualInfo ν x s ≤ objective ν y s :=
    (residual_mono ν s f).trans ((le_max_right _ _).trans (tension_le ν y s))
  have e : weighted p ν x s = _ := weighted_eq p h s
  unfold weighted at e
  linarith only [e,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (price_mem p).2.le),
    mul_le_mul_of_nonneg_left t (coeff_pos p).le]

/-- No decoder, product posterior, or local experiment is required. -/
theorem universal_log :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 0 < n → ∀ {F S Y : Type} [Fintype F]
      {ν : Law F} {z : F → Fin n → State} {y : Bool → F → Y},
      ν.Push ((square p).iid n) z →
      (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) →
      info ν y ≤ info ((square p).iid n) (words n read) → ∀ s : F → S,
      n * binaryRate p.p + c * logSize n ≤ objective ν y s := by
  obtain ⟨C,u,m⟩ := stability p
  have a := sub_pos.mpr (price_mem p).2
  let M := max (2 * C) (1 / (1 - price p))
  have v : 0 < M := lt_of_lt_of_le (by positivity : 0 < 2 * C) (le_max_left _ _)
  have j : 1 ≤ M * (1 - price p) := (div_le_iff₀ a).mp (le_max_right _ _)
  obtain ⟨c,b,k⟩ := log_from_gap p (one_div_pos.mpr (show 0 < 2 * M by positivity))
    (2 * log (windowFactor p) + 4)
  refine ⟨c,b,fun {n} l {F S Y} _ {ν z y} h f g s => ?_⟩
  refine le_trans (add_le_add le_rfl (k n l)) ?_
  rw [add_max]
  refine max_le (gap_bound p h l f g s) ?_
  rw [add_comm,← le_sub_iff_add_le,div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀' (show 0 < 2 * M by positivity)).mpr
  have r : 2 * C ≤ M := le_max_left _ _
  linarith only [tree_cost p h l s m u,
    mul_le_mul_of_nonneg_left (joint_cost p h f g s) v.le,
    mul_le_mul_of_nonneg_right j (ν.given_nonneg s z),
    mul_le_mul_of_nonneg_right r (total_nonneg p (ν := ν) (z := z) (s := s))]

end Rati.Condensation.NoisyParity.Words.Rigidity
