/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ActionStability
import Rati.Learning.PanelMixture
import Rati.Learning.PanelEstimator

/-! # How well must an experiment resolve a finite decision?

Compare payoff differences only between essential actions. To
lower-bound regret, select a pair of close truths with the
largest unavoidable sum of regrets. The pair can be different
from the one maximizing any given payoff discrepancy.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
variable [TopologicalSpace W] {M : Mixtures W}
variable {B : Type*} [Fintype B] [Nonempty B] {u : W → B → ℝ} {L : W → B → ℝ}
    {a b : B} {t r : ℝ}

def menuModulus (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (u : W → B → ℝ) := by
  classical
  exact finMax (fun ab : B × B => if Essential u ab.1 ∧ Essential u ab.2 then
    modulus N p (payoffGap u ab.1 ab.2) else 0)

def conflict (L : W → B → ℝ) (x y : W) := finMin fun b => L x b + L y b

omit [TopologicalSpace W] [Fintype I] in
theorem conflict_nonneg (hn : ∀ w b, 0 ≤ L w b) (x y : W) : 0 ≤ conflict L x y :=
  le_finMin_iff.mpr fun b => add_nonneg (hn x b) (hn y b)

omit [Fintype I] in
theorem conflict_continuous (hl : ∀ b, Continuous (fun w => L w b)) :
    Continuous (fun z : W × W => conflict L z.1 z.2) :=
  Continuous.finset_inf'_apply (f := fun b (z : W × W) => L z.1 b + L z.2 b)
    Finset.univ_nonempty (fun b _ => ((hl b).comp continuous_fst).add
      ((hl b).comp continuous_snd))

omit [TopologicalSpace W] in
theorem gap_le_menu (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ)
    (ha : Essential u a) (hb : Essential u b) :
    modulus N p (payoffGap u a b) ≤ menuModulus N p u := by
  unfold menuModulus
  refine le_trans ?_ (le_finMax _ (a,b))
  exact (ite_eq_left (And.intro ha hb)).symm.le

omit [TopologicalSpace W] in
theorem menu_le (hr : 0 ≤ r) (h : ∀ a, Essential u a → ∀ b, Essential u b →
    modulus N p (payoffGap u a b) ≤ r) : menuModulus N p u ≤ r := by
  refine finMax_le_iff.mpr fun ab => ?_
  split
  · next hh => exact h _ hh.1 _ hh.2
  exact hr

variable [CompactSpace W] [Nonempty W]

theorem menu_nonneg (N : I → ℕ) (hp : ContinuousLaws p)
    (hu : ∀ a, Continuous (fun w => u w a)) : 0 ≤ menuModulus N p u := by
  obtain ⟨a⟩ := ‹Nonempty B›
  unfold menuModulus
  refine le_trans ?_ (le_finMax _ (a,a))
  split
  · exact modulus_nonneg N hp (payoffGap_continuous hu _ _)
  exact le_rfl

theorem worst_conflict (N : I → ℕ) (hp : ContinuousLaws p)
    (hl : ∀ a, Continuous (fun w => L w a)) :
    ∃ x y, separation N p x y ≤ 1 ∧ ∀ z w, separation N p z w ≤ 1 →
      ∃ a, L z a + L w a ≤ conflict L x y := by
  obtain ⟨x⟩ := ‹Nonempty W›
  obtain ⟨q, hq, hm⟩ := (hp.close_pairs N).isCompact.exists_isMaxOn
    ⟨(x, x), show separation N p x x ≤ 1 by rw [separation_self]; exact zero_le_one⟩
    (conflict_continuous hl).continuousOn
  refine ⟨q.1, q.2, hq, fun v w h => ?_⟩
  obtain ⟨a, ha⟩ := finMin_exists (fun b => L v b + L w b)
  exact ⟨a, ha.symm.trans_le (hm (show (v, w) ∈ {z : W × W | separation N p z.1 z.2 ≤ 1}
    from h))⟩

theorem menu_lower_pair (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hu : ∀ a, Continuous (fun w => u w a)) (hm : ∀ a, M.Affine (fun w => u w a))
    (ht : StableFraction M u t) :
    ∃ x y, separation N p x y ≤ 1 ∧
      t * menuModulus N p u ≤ 2 * (Fintype.card B : ℝ) * conflict (actionRegret u) x y := by
  obtain ⟨x, y, hh, h⟩ := worst_conflict N hp (continuous_actionRegret hu)
  refine ⟨x, y, hh, ?_⟩
  have hn := conflict_nonneg (actionRegret_nonneg u) x y
  rw [mul_comm t, ← le_div_iff₀ ht.1.1]
  refine menu_le (div_nonneg (by positivity) ht.1.1.le) fun a ea b eb => ?_
  obtain ⟨v, w, hv, he⟩ := modulus_attained N hp (payoffGap_continuous hu a b)
  rw [he, le_div_iff₀ ht.1.1, mul_comm _ t]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.1.le).trans
    (ht.gap (x := v) (y := w) hu hm ?_ ea eb)
  intro z
  refine h _ _ ((ha.background N _ _ _ ⟨ht.1.1.le, ht.1.2⟩).trans ?_)
  exact (mul_le_of_le_one_left (separation_nonneg _ _ _ _) ht.1.2).trans hv

end Rati.Learning.Experiments.Panels
