/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BinaryTesting
import Rati.Learning.RandomReport
import Rati.Learning.PanelMessageLimit

/-!
# Infinite-range targets require unbounded total signal

This holds for arbitrary experiments, including a joint observation of
many histories. The encoder can randomize and see every previous output.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Panel RandomReport

variable {Y W : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (W i)]
    {Θ D : Type*} [MetricSpace D] {N : ℕ → ℕ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : ∀ i, Θ → ProbDist (W i) ℝ} {F : Θ → D}

def Central (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : ∀ i, Θ → ProbDist (W i) ℝ) (F : Θ → D) : Prop :=
  ∃ (g : ∀ i, W i → ProbDist (Fin (N i) → Y i) ℝ) (d : ∀ i, (Fin (N i) → Y i) → D),
    (∀ i w, Feedback (K i) (g i w)) ∧ Experiments.Consistent (fun i x => (p i x).bind (g i)) F d

theorem Central.raw (h : Central K p F) : ∃ d, Experiments.Consistent p F d := by
  obtain ⟨g, d, _, hd⟩ := h
  exact input p g hd (fun _ _ => rfl)

theorem Central.packing (h : Central K p F) {S : Finset D} (hs : (S : Set D) ⊆ range F) :
    ∀ᶠ i in atTop, (S.card : ℝ) / 4 ≤ Real.exp (total (K i)) := by
  classical
  obtain ⟨g, d, hf, hd⟩ := h
  obtain ⟨ε, hε, e⟩ := packing_radius S
  choose x hx using fun a : S => hs a.property
  have u : ∀ᶠ i in atTop, ∀ a : S,
      1 / 2 ≤ ((p i (x a)).bind (g i)).chance (fun w => dist (d i w) a.val < ε) := by
    refine eventually_all.mpr fun a => ?_
    filter_upwards [(hd (x a) ε hε).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
      with i hi
    rw [Experiments.error, hx] at hi
    let P := (p i (x a)).bind (g i)
    have v : P.chance (fun w => ε ≤ dist (d i w) a.val) +
        P.chance (fun w => dist (d i w) a.val < ε) = 1 := by
      rw [ProbDist.chance, ProbDist.chance, ← ProbDist.expect_add]
      refine Eq.trans ?_ (P.expect_const 1)
      apply ProbDist.expect_congr
      intro w
      simp only [← not_le]
      split_ifs <;> norm_num
    change P.chance _ < _ at hi
    change _ ≤ P.chance _
    linarith only [hi, v]
  filter_upwards [u] with i hi
  refine le_trans ?_ (BinaryLink.packing (fun a : S => p i (x a)) (hf i) (d i) e)
  calc
    _ = ∑ _ : S, (1 / 2 : ℝ)^2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (by norm_num) (hi a) _

theorem Central.grows (h : Central K p F) (hi : (range F).Infinite) :
    Tendsto (fun i => total (K i)) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * Real.exp r)
  obtain ⟨S, u, v⟩ := hi.exists_subset_card_eq k
  filter_upwards [h.packing u] with i he
  rw [v] at he
  exact Real.exp_le_exp.mp (by linarith)

end Rati.Learning.BinaryLink
