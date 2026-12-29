/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.UniformCountCurve
import Rati.Learning.SquareCurve

/-! # Threshold rules after a finite initialization period

Replacing all initial decisions changes every share by at most the
same vanishing fraction. Both pointwise and uniform statements can
therefore use a threshold that only applies eventually.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}
open Occupation
variable {δ : ℝ} {n i j m : ℕ}
variable {F : ℝ → ℝ} {s : Finset ℝ}
variable {φ : ℕ → ℕ} {D : ℕ → ℝ → ℝ}
variable {A B : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
variable {d e : ℝ → ℕ → Prop}

/-- No constraint on the first finitely many observations. -/
def EventualCut (Y : ℕ → ℝ) (d : ℝ → ℕ → Prop) :=
  ∀ᶠ i in atTop, ∀ b, (Y i < b → d b i) ∧ (d b i → Y i ≤ b)

def SameTail (d e : ℝ → ℕ → Prop) :=
  ∀ᶠ i in atTop, ∀ b, d b i ↔ e b i

theorem EventualCut.extend (h : EventualCut Y d) :
    ∃ e, CutRule Y e ∧ SameTail d e := by
  let e := fun b i => Y i < b ∨ (Y i = b ∧ d b i)
  refine ⟨e, ⟨fun _ _ => Or.inl, fun _ _ he => he.elim LT.lt.le (fun he => he.1.le)⟩, ?_⟩
  filter_upwards [h] with i hi b
  exact ⟨fun hd => ((hi b).2 hd).lt_or_eq.imp_right (fun he => ⟨he, hd⟩),
    fun he => he.elim (hi b).1 And.right⟩

theorem SameTail.symm (h : SameTail d e) : SameTail e d :=
  h.mono fun _ hi b => (hi b).symm

theorem SameTail.bound (h : SameTail d e) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b, dist (countCurve d n b) (countCurve e n b) < ε := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  have hu : Tendsto (fraction Occupation.count (fun i => i < k)) atTop (𝓝 0) := by
    apply count_weights.mean_zero
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with i hi
    simp only [hi.not_gt, ite_false]
  filter_upwards [hu.eventually (gt_mem_nhds he)] with n hn b
  rw [dist_eq_norm, Real.norm_eq_abs]
  refine lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨?_, ?_⟩) hn
  · exact fraction_sub_le count_weights.nonneg (fun i hd he =>
      lt_of_not_ge fun hi => he ((hk i hi b).mp hd)) _
  exact fraction_sub_le count_weights.nonneg (fun i he hd =>
    lt_of_not_ge fun hi => hd ((hk i hi b).mpr he)) _

theorem SameTail.transfer (h : SameTail d e) (hp : StrictMono φ)
    (hf : CurveLimit (countCurve d) φ F) : CurveLimit (countCurve e) φ F := by
  intro b
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hp.tendsto_atTop.eventually (h.symm.bound (half_pos he)),
    Metric.tendsto_nhds.mp (hf b) _ (half_pos he)] with k hk ht
  exact (dist_triangle _ (countCurve d (φ k) b) _).trans_lt (by linarith only [hk b, ht])

theorem SameTail.transfer_uniform (h : SameTail d e) (hp : StrictMono φ)
    (hf : UniformLimit (countCurve d) φ F) : UniformLimit (countCurve e) φ F := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [hp.tendsto_atTop.eventually (h.bound (half_pos he)),
    Metric.tendstoUniformly_iff.mp hf _ (half_pos he)] with k hk ht b
  exact (dist_triangle _ (countCurve d (φ k) b) _).trans_lt (by linarith only [ht b, hk b])

theorem EventualCut.uniform (h : EventualCut Y d) (hp : StrictMono φ)
    (hf : ContinuousShare F) (he : CurveLimit (countCurve d) φ F) :
    UniformLimit (countCurve d) φ F := by
  obtain ⟨_, hc, hs⟩ := h.extend
  exact hs.symm.transfer_uniform hp (hc.uniform hf (hs.transfer hp he))

theorem EventualCut.necessary (h : EventualCut Y d) (hp : StrictMono φ)
    (he : UniformLimit (countCurve d) φ F) (ht : RareLevels Y) : ContinuousShare F := by
  obtain ⟨_, hc, hs⟩ := h.extend
  exact hc.necessary hp (hs.transfer_uniform hp he) ht

end Rati.Learning.Tube
