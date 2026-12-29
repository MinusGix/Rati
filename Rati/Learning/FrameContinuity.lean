/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DecisionBasis

/-!
# Continuity of the decision coordinates

If a sequence approaches a parameter with a persistent change
in coordinates, offset the change by moving along a small cube.
A limit of these exchanges would erase a nonzero direction in the cube.
-/

noncomputable section
namespace Rati.Learning.Experiments.Mixtures
open Filter Set
open scoped Topology

variable {Θ D : Type*} [TopologicalSpace Θ] [MetricSpace D]
    {M : Mixtures Θ} {F : Θ → D} {x y : Θ}
    {d k : ℕ} {o : Θ} {a : Fin d → Θ} {v : Θ → Fin d → ℝ}

theorem Same.limit (hf : Continuous F) {s u : ℕ → Θ}
    (hs : Tendsto s atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 y))
    (h : ∀ i, M.Same F (s i) (u i)) : M.Same F x y := by
  intro z t ht
  have step {s : ℕ → Θ} {x : Θ} (hs : Tendsto s atTop (𝓝 x)) :
      Tendsto (fun i => F (M.mix z (s i) t)) atTop (𝓝 (F (M.mix z x t))) :=
    ((hf.comp M.continuous).tendsto (z, x, t)).comp
      (tendsto_const_nhds.prodMk_nhds (hs.prodMk_nhds tendsto_const_nhds))
  exact tendsto_nhds_unique_of_eventuallyEq (step hs) (step hu)
    (.of_forall fun i => h i z t ht)

namespace Frame

/-- A displacement in the coordinate system can be compensated
exactly by a change of background. -/
theorem balance (h : M.Frame F o a v) (C : M.Cube o a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {w : Fin d → ℝ} (hw : ‖w‖ ≤ 2) :
    M.Same F (M.mix (C.map 0) x t) (M.mix (C.map w) y t) ↔
      t • (v x - v y) = (1-t) • (C.r • w) := by
  rw [← h.same, h.affine _ _ _ ht, h.affine _ _ _ ht, ← h.realize C hw,
    smul_sub, smul_sub, sub_eq_sub_iff_add_eq_add, add_comm (t • v x)]

open Metric

private theorem no_gap (h : M.Frame F o a v)
    {s : ℕ → Θ} (hs : Tendsto s atTop (𝓝 x))
    {δ : ℝ} (hp : 0 < δ) (hg : ∀ i, δ ≤ ‖v (s i) - v x‖) : False := by
  let C := M.cube o a
  let q (i) := v (s i) - v x
  let w (i) := ‖q i‖⁻¹ • q i
  let t (i) := C.r / (C.r + ‖q i‖)
  let U := C.r / (C.r + δ)
  have hr := C.pos
  have hu : U < 1 := (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hp)
  have hq (i) : 0 < ‖q i‖ := hp.trans_le (hg i)
  have hw (i) : ‖w i‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hq i).le), inv_mul_cancel₀ (hq i).ne']
  have ht (i) : t i ∈ Icc (0 : ℝ) U :=
    ⟨by unfold t; positivity, div_le_div_of_nonneg_left hr.le (by positivity)
      (add_le_add_right (hg i) _)⟩
  have he (i) : M.Same F (M.mix (C.map 0) (s i) (t i)) (M.mix (C.map (w i)) x (t i)) := by
    rw [h.balance C ⟨(ht i).1, (ht i).2.trans hu.le⟩ (by rw [hw]; norm_num)]
    change t i • q i = _ • (C.r • (‖q i‖⁻¹ • q i))
    rw [smul_smul C.r, smul_smul]
    have := hq i
    congr 1
    unfold t
    field_simp
    ring
  have hm (i) : (w i, t i) ∈ sphere (0 : Fin d → ℝ) 1 ×ˢ Icc (0 : ℝ) U :=
    ⟨by simp [hw], ht i⟩
  obtain ⟨⟨z,u⟩, ⟨hz,hl⟩, φ, hφ, hlm⟩ :=
    ((isCompact_sphere _ _).prod isCompact_Icc).tendsto_subseq hm
  have hz' : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have hu' : u < 1 := hl.2.trans_lt hu
  have hw' : Tendsto (w ∘ φ) atTop (𝓝 z) := hlm.fst_nhds
  have ht' : Tendsto (t ∘ φ) atTop (𝓝 u) := hlm.snd_nhds
  have hn : M.Same F (M.mix (C.map 0) x u) (M.mix (C.map z) x u) := by
    refine Same.limit h.target ?_ ?_ fun i => he (φ i)
    · exact (M.continuous.tendsto (C.map 0, x, u)).comp
        (tendsto_const_nhds.prodMk_nhds ((hs.comp hφ.tendsto_atTop).prodMk_nhds ht'))
    exact (M.continuous.tendsto (C.map z, x, u)).comp
      (((C.continuous.tendsto _).comp hw').prodMk_nhds (tendsto_const_nhds.prodMk_nhds ht'))
  rw [h.balance C ⟨hl.1, hu'.le⟩ (by rw [hz']; norm_num), sub_self, smul_zero] at hn
  exact smul_ne_zero (sub_pos.mpr hu').ne' (smul_ne_zero hr.ne'
    (norm_ne_zero_iff.mp (by rw [hz']; exact one_ne_zero))) hn.symm

/-- Continuity of the target forces continuity of every coordinate. -/
theorem continuous [SequentialSpace Θ] (h : M.Frame F o a v) : Continuous v := by
  refine continuous_iff_seqContinuous.mpr fun {s x} hs => Metric.tendsto_nhds.mpr fun δ hp => ?_
  by_contra! hg
  have he (n : ℕ) : ∃ i, n ≤ i ∧ δ ≤ ‖v (s i) - v x‖ := by
    obtain ⟨i, hi, hn⟩ := (hg.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨i, hn, by simpa [dist_eq_norm] using hi⟩
  choose φ hφ hδ using he
  exact h.no_gap (hs.comp (tendsto_atTop_mono hφ tendsto_id)) hp hδ

end Frame

end Rati.Learning.Experiments.Mixtures
