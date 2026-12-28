/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CompactStopping

/-!
# Probability of ever answering near conflicting decisions

If another answer approaches an equivalent parameter, the chance of
ever answering is at most δ plus a constant times the square root of δ.
At an actual boundary of different answers the sharper bound is 2δ.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.CompactSpeed

open Rati.Learning Classification SpeedBand BinaryEvidence Set Filter MeasureTheory
open scoped Topology

variable {Θ A : Type*} {p : Θ → ℝ × ℝ} {f : Θ → A} {δ : ℝ}
  {D : Decision Bool A} {v : ℝ × ℝ} {θ : Θ}

def gives (D : Decision Bool A) (a : A) : PrefixEvent Bool := fun n x => D n x = some a

theorem compatible_gap (hv : v ∈ compatible (encodePair (p θ))) :
    Summable (fun i => (logits v i - path (p θ).1 (p θ).2 i) ^ 2) := by
  by_cases h : finite (encodePair (p θ))
  · have hf := finite_summable hv.1 ((compatible_finite h hv.1).mp hv)
    have ht := path_summable.mpr ((finite_encode _).mp h)
    refine (hf.add ht |>.mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => ?_
    linarith only [sq_nonneg (logits v i + path (p θ).1 (p θ).2 i)]
  rw [compatible_active h hv, logits_encode]
  simp

variable (hs : StreamSafe (actions ∘ p) f D δ)
include hs

theorem say_limit (h : v ∈ closure ((encodePair ∘ p) '' {u | f u ≠ f θ})) :
    (law v).real (gives D (f θ)).ever ≤ δ := by
  let R := gives D (f θ)
  refine le_of_tendsto (R.deadline_limit (law v)) (Eventually.of_forall fun n => ?_)
  have he : IsClosed {w | (law w).real (R.deadline n) ≤ δ} :=
    isClosed_le (prefix_continuous n {a | R.byTime n a}) continuous_const
  refine closure_minimal ?_ he h
  rintro _ ⟨u,hu,rfl⟩
  change (law (encodePair (p u))).real (R.deadline n) ≤ δ
  rw [law_encode]
  refine le_trans (measureReal_mono ((R.deadline_subset n).trans
    (PrefixEvent.ever_mono R ?_))) (hs u)
  exact fun _ _ ha => ⟨f θ,ha,Ne.symm hu⟩

theorem answers_le (θ : Θ) :
    (actions (p θ)).real D.answers.ever ≤ δ + (actions (p θ)).real (gives D (f θ)).ever := by
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add_left (hs θ) _))
  rintro x ⟨n,hn⟩
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hn
  by_cases he : a = f θ
  · exact Or.inr ⟨n, ha.trans (congrArg some he)⟩
  exact Or.inl ⟨n,a,ha,he⟩

theorem limit_bound (hv : v ∈ compatible (encodePair (p θ)))
    (h : v ∈ closure ((encodePair ∘ p) '' {u | f u ≠ f θ})) :
    (actions (p θ)).real D.answers.ever ≤
      δ + Real.sqrt δ * Real.exp (energyGap (path (p θ).1 (p θ).2) (logits v) / 2) := by
  refine (answers_le hs θ).trans (add_le_add_right ?_ _)
  refine (stream_compare (compatible_gap hv) (gives D (f θ)).measurable_ever).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (say_limit hs h)) (Real.exp_pos _).le

theorem boundary_bound (h : encodePair (p θ) ∈ closure ((encodePair ∘ p) '' {u | f u ≠ f θ})) :
    (actions (p θ)).real D.answers.ever ≤ 2 * δ := by
  have he := say_limit hs h
  rw [law_encode] at he
  rw [two_mul]
  exact (answers_le hs θ).trans (add_le_add_right he _)

end Rati.SLT.DiscountProbe.Ages.CompactSpeed
