/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryCode
import Rati.Learning.BinaryLimit

/-!
# Relaying a decision made from the entire observation

A deterministic encoder with no feedback suffices for every
compact-range decision whenever total strength tends to infinity.
The proof tracks the stagewise error before and after transmission.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments Real

variable {Θ D : Type*} [MetricSpace D] {Y W : ℕ → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (W i)] {N : ℕ → ℕ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : Sequence Θ W} {F : Θ → D}

/-- The sender chooses all inputs deterministically from the entire
observation. The error guarantee is uniform over the parameter. -/
def Joint (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ W) (F : Θ → D) :=
  ∃ (b : ∀ i, W i → Fin (N i) → Bool) (d : ∀ i, (Fin (N i) → Y i) → D),
    Uniform (fun i x => (p i x).bind (sendWord (K i) ∘ b i)) F d

theorem Joint.central (h : Joint K p F) : Central K p F := by
  obtain ⟨b, d, hd⟩ := h
  exact ⟨_, d, fun i w => transmit_feedback (K i) (b i w), hd.consistent⟩

theorem compact_codes {T : Set D} (ht : IsCompact T) (hn : T.Nonempty)
    (hg : Tendsto (fun i => total (K i)) atTop atTop) :
    ∃ (b : ∀ i, T → Fin (N i) → Bool) (d : ∀ i, (Fin (N i) → Y i) → D),
      Uniform (fun i x => sendWord (K i) (b i x)) (fun x : T => x.val) d := by
  classical
  let J (i : ℕ) := (T → Fin (N i) → Bool) × ((Fin (N i) → Y i) → D)
  let _ : ∀ i, Nonempty (J i) := fun _ => ⟨fun _ _ => false, fun _ => hn.choose⟩
  let A (i : ℕ) (a : J i) (x : T) := sendWord (K i) (a.1 x)
  suffices ∃ a : ∀ i, J i, Uniform (fun i => A i (a i)) (fun x : T => x.val)
      (fun i => (a i).2) by
    obtain ⟨a, ha⟩ := this
    exact ⟨fun i => (a i).1, fun i => (a i).2, ha⟩
  apply uniform_select_law A (fun _ a => a.2)
  intro ε hε
  obtain ⟨s, _, hs, hu⟩ := ht.finite_cover_balls hε
  have h (x : T) : ∃ a : s, dist a.val x.val < ε := by
    obtain ⟨a, ha, e⟩ := mem_iUnion₂.mp (hu x.property)
    exact ⟨⟨a, ha⟩, (dist_comm _ _).trans_lt e⟩
  choose j hj using h
  have : Nonempty s := ⟨j ⟨_, hn.choose_spec⟩⟩
  let _ := hs.fintype
  have e : Tendsto (fun i => (Fintype.card s - 1 : ℝ) * exp (-total (K i) / 4)) atTop
      (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp hg).atBot_div_const (by norm_num : (0 : ℝ) < 4))).const_mul
        (Fintype.card s - 1 : ℝ)
  filter_upwards [e.eventually_lt_const hε] with i hi
  obtain ⟨c, d, hd⟩ := transmit_bound (I := s) (K i)
  refine ⟨⟨c ∘ j, fun w => (d w).val⟩, fun x => (ProbDist.chance_mono _ ?_).trans
    ((hd (j x)).trans hi.le)⟩
  intro w hw he
  exact hw.not_gt (he.symm ▸ hj x : dist (d w).val x.val < ε)

theorem relay_error [Nonempty Θ] (hc : IsCompact (range F))
    (hg : Tendsto (fun i => total (K i)) atTop atTop) (p : Sequence Θ W) (R : Rule W D) :
    ∃ (b : ∀ i, W i → Fin (N i) → Bool) (d : ∀ i, (Fin (N i) → Y i) → D),
      ∀ ε > 0, ∀ δ > 0, ∀ᶠ i in atTop, ∀ x,
        error (fun i x => (p i x).bind (sendWord (K i) ∘ b i)) F d i x ε ≤
          error p F R i x (ε / 4) + δ := by
  classical
  have h (z : D) : ∃ y : range F, ∀ x, dist z y.val ≤ dist z (F x) := by
    obtain ⟨y, hy, u⟩ := hc.exists_isMinOn (range_nonempty _)
      ((continuous_const (y := z)).dist continuous_id).continuousOn
    exact ⟨⟨y, hy⟩, fun x => u (mem_range_self x)⟩
  choose fit hf using h
  obtain ⟨c, d, hu⟩ := compact_codes hc (range_nonempty _) hg
  refine ⟨fun i => c i ∘ fit ∘ R i, d, fun ε hε δ hδ => ?_⟩
  filter_upwards [hu _ (half_pos hε) δ hδ] with i hi x
  let P := p i x
  change (P.bind _).chance _ ≤ P.chance _ + δ
  rw [ProbDist.chance, ProbDist.expect_bind, ProbDist.chance, ← P.expect_const δ,
    ← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro w
  let y := fit (R i w)
  let Q := sendWord (K i) (c i y)
  dsimp only [Function.comp_apply]
  by_cases bad : ε / 4 ≤ dist (R i w) (F x)
  · rw [ite_eq_left bad]
    apply le_trans _ (le_add_of_nonneg_right hδ.le)
    refine le_trans ?_ (Q.expect_const 1).le
    exact Q.expect_mono fun _ => by split <;> norm_num
  rw [ite_eq_right bad, zero_add]
  refine (Q.chance_mono ?_).trans (hi y)
  intro z hz
  have hy : dist (R i w) y.val ≤ dist (R i w) (F x) := hf _ x
  have ht := dist_triangle (d i z) y.val (F x)
  have hv := dist_triangle_left y.val (F x) (R i w)
  linarith only [ht, hv, hy, hz, bad]

theorem joint_of_estimable [Nonempty Θ] (hc : IsCompact (range F))
    (hg : Tendsto (fun i => total (K i)) atTop atTop) (he : Estimable p F) : Joint K p F := by
  obtain ⟨R, hu⟩ := he
  obtain ⟨b, d, h⟩ := relay_error hc hg p R
  refine ⟨b, d, fun ε hε δ hδ => ?_⟩
  filter_upwards [h ε hε _ (half_pos hδ), hu (ε / 4) (by positivity) _ (half_pos hδ)]
    with i hi hi' x
  exact (hi x).trans (by linarith only [hi' x])

/-- For a compact infinite range this criterion applies to arbitrary
finite experiments, without continuity or uniform consistency in x. -/
theorem central_iff [Nonempty Θ] (hc : IsCompact (range F)) (hi : (range F).Infinite) :
    Central K p F ↔ (∃ R, Consistent p F R) ∧ Tendsto (fun i => total (K i)) atTop atTop := by
  refine ⟨fun h => ⟨h.raw, h.grows hi⟩, ?_⟩
  rintro ⟨⟨R, hu⟩, hg⟩
  obtain ⟨b, d, h⟩ := relay_error hc hg p R
  refine ⟨_, d, fun i w => transmit_feedback (K i) (b i w), fun x ε hε =>
    Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
  filter_upwards [h ε hε _ (half_pos hδ),
    (hu x (ε / 4) (by positivity)).eventually_lt_const (half_pos hδ)] with i he ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ error _ _ _ _ _ _ from
    ProbDist.chance_nonneg _ _)]
  exact (he x).trans_lt (by linarith only [ht])

end Rati.Learning.BinaryLink
