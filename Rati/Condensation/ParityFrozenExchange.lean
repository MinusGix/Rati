/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenLabels

/-!
# Comparing any two frozen optimal shared records

Choose any two different test noises. The sample counts and
the two resulting total variations determine the entire question
of exact simulation for arbitrary finite sample sizes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open Channel.BinaryMixture

namespace Device

variable (D : Device) {x y : Noise} {m n : ℕ}

theorem gate_tv (x y : Noise) : tvDist (D.gates x) (D.gates y) = |x.p - y.p| / 2 := by
  rw [tvDist, Fintype.sum_bool]
  simp only [gates, D.gate_yes, D.gate_no]
  rw [show (1-x.p)/2 - (1-y.p)/2 = (y.p - x.p) / 2 by ring,
    show (1+x.p)/2 - (1+y.p)/2 = (x.p - y.p) / 2 by ring,
    abs_div, abs_div, abs_sub_comm y.p, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem ordered_tv (a : Design) (x y : Noise) :
    tvDist (D.ordered a x) (D.ordered a y) = tvDist (D.gates x) (D.gates y) * a.sensitivity := by
  rw [ordered, tv_rows, a.post_tv, D.gate_tv]
  simp only [gates, D.gate_yes]
  rw [show (1-x.p)/2 - (1-y.p)/2 = (y.p - x.p) / 2 by ring,
    abs_div, abs_sub_comm y.p, abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem gate_strict (a : Design) (hne : x ≠ y) :
    tvDist (D.ordered a x) (D.ordered a y) < tvDist (D.gates x) (D.gates y) := by
  rw [D.ordered_tv, D.gate_tv]
  have hd := sub_ne_zero.mpr (Noise.p_injective.ne hne)
  exact mul_lt_of_lt_one_right (by positivity) (by linarith only [a.valid.2.1, keep_box.2])

theorem ordered_tv_iff (a b : Design) (hne : x ≠ y) :
    tvDist (D.ordered b x) (D.ordered b y) ≤ tvDist (D.ordered a x) (D.ordered a y) ↔
      a.noise.p ≤ b.noise.p := by
  rw [D.ordered_tv, D.ordered_tv, D.gate_tv, ← Design.sensitivity_iff]
  have hd := sub_ne_zero.mpr (Noise.p_injective.ne hne)
  exact mul_le_mul_iff_right₀ (by positivity)

theorem gate_to_gate :
    (D.gates.iid m).BlackwellDominates (D.gates.iid n) ↔ n ≤ m := by
  refine ⟨fun h => ?_, D.gates.iid_blackwellDominates_of_le⟩
  have h' := h.trans ((show D.gates.BlackwellDominates D.flags from ⟨post, D.simulate⟩).iid n)
  exact D.gate_count.mp h'

theorem gate_to_ordered (b : Design) :
    (D.gates.iid m).BlackwellDominates ((D.ordered b).iid n) ↔ n ≤ m := by
  constructor
  · intro h
    have hh : ((Channel.id.comp D.gates).iid m).BlackwellDominates
        ((b.post.comp D.gates).iid n) := by rwa [Channel.id_comp]
    exact sample_size (D.rich _) b.post_changes hh
  intro h
  exact (D.gate_to_gate.mpr h).trans
    ((show D.gates.BlackwellDominates (D.ordered b) from ⟨b.post, rfl⟩).iid n)

theorem ordered_to_gate (a : Design) (m : ℕ) (hn : 0 < n) :
    ¬ ((D.ordered a).iid m).BlackwellDominates (D.gates.iid n) := by
  intro h
  have hh : ((a.post.comp D.gates).iid m).BlackwellDominates
      ((Channel.id.comp D.gates).iid n) := by rwa [Channel.id_comp]
  have e := row_nonneg (D.rich _) hn hh a.extend_post true
  norm_num [row, Channel.id] at e

theorem ordered_to_ordered (a b : Design) (hn : 0 < n) :
    ((D.ordered a).iid m).BlackwellDominates ((D.ordered b).iid n) ↔
      n ≤ m ∧ a.noise.p ≤ b.noise.p := by
  constructor
  · intro h
    refine ⟨sample_size (D.rich _) b.post_changes h, le_of_not_gt fun hl => ?_⟩
    obtain ⟨_, he, hf⟩ := Design.blocks_return hl
    exact hf.not_ge (row_nonneg (D.rich _) hn h he _)
  rintro ⟨hc, ho⟩
  exact ((D.ordered a).iid_blackwellDominates_of_le hc).trans
    (((Design.dilute_post ho).precomp D.gates).iid n)

variable {D} {Y Z : Type} [Fintype Y] [Fintype Z] {K : Channel Noise Y ℝ}
  {L : Channel Noise Z ℝ} {u v : Noise}

/-- For frozen optimal records, TV at any two test settings
determines the simulation order. Simulation itself must work at
every noise, with one fixed randomized rule. -/
theorem Fitted.exchange (a : D.Fitted u K) (b : D.Fitted v L) (hn : 0 < n) (hne : x ≠ y) :
    (K.iid m).BlackwellDominates (L.iid n) ↔
      n ≤ m ∧ tvDist (L x) (L y) ≤ tvDist (K x) (K y) := by
  rcases a with ⟨_, f⟩|⟨hu, f⟩ <;> rcases b with ⟨_, g⟩|⟨hv, g⟩ <;>
    rw [f.exchange g, f.tv, g.tv]
  · simp [D.gate_to_gate]
  · rw [D.gate_to_ordered, and_iff_left (D.gate_strict _ hne).le]
  · exact iff_of_false (D.ordered_to_gate _ _ hn)
      (fun h => (D.gate_strict _ hne).not_ge h.2)
  rw [D.ordered_to_ordered _ _ hn, D.ordered_tv_iff _ _ hne]

/-- Two strictly ordered design noises suffice without any
calibration, even when the higher one is the crossing. -/
theorem Fitted.mono (a : D.Fitted u K) (b : D.Fitted v L) (h : u.p < v.p) :
    K.BlackwellDominates L := by
  rcases a with ⟨_, f⟩|⟨hu, f⟩ <;> rcases b with ⟨lo, g⟩|⟨hv, g⟩
  · exact f.1.trans g.2
  · exact f.1.trans ((show D.gates.BlackwellDominates (D.ordered ⟨v, hv⟩)
      from ⟨_, rfl⟩).trans g.2)
  · exact (h.not_ge (lo.trans hu)).elim
  exact f.1.trans (((Design.dilute_post (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) h.le).precomp
    D.gates).trans g.2)

theorem Fitted.retention (a : D.Fitted u K) (hn : 0 < n) (hne : x ≠ y)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ((D.partialGates hr).iid n).BlackwellDominates (K.iid n) ↔
      tvDist (K x) (K y) ≤ tvDist (D.gates x) (D.gates y) * r := by
  have hp : 0 < tvDist (D.gates x) (D.gates y) := by
    rw [D.gate_tv]
    have hd := sub_ne_zero.mpr (Noise.p_injective.ne hne)
    positivity
  have hl := Channel.BlackwellDominates.refl (D.partialGates hr)
  have hself : Same (D.partialGates hr) (D.partialGates hr) := ⟨hl, hl⟩
  rcases a with ⟨_, h⟩|⟨_, h⟩ <;> rw [hself.exchange h, h.tv, partialGates]
  · have ht : tvDist (Channel.id (Θ := Bool) (R := ℝ) false) (Channel.id true) = 1 := by
      norm_num [Channel.id, tvDist]
    have he := retain_iid_iff (D.rich n) hn (Channel.id (Θ := Bool)) hr
    rw [Channel.id_comp, ht] at he
    rw [he]
    simpa only [mul_one] using
      (show tvDist (D.gates x) (D.gates y) * 1 ≤ tvDist (D.gates x) (D.gates y) * r ↔
        1 ≤ r from mul_le_mul_iff_right₀ hp).symm
  rw [ordered, retain_iid_iff (D.rich n) hn, Design.post_tv]
  rw [← ordered, D.ordered_tv, mul_le_mul_iff_right₀ hp]

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
