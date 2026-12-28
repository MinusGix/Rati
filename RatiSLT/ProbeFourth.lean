/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OriginAccuracy
import RatiSLT.TangentAlignment

/-! # Fourth powers along adaptive probes of harmonic order -/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {k m : ℕ} {r e s p l u v : ℝ}
open ProductModel BinaryEvidence

/-- Observed information without the additive regularizer. -/
def infoPath (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  strength (H.designs X ω i)

theorem time_info (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    H.timePath X i ω = 2 + H.infoPath X ω i := rfl

theorem fourth_path (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    fourthStrength (H.designs X ω n) = ∑ i ∈ Finset.range n, H.infoStep X ω i ^ 2 := by
  induction n with
  | zero => simp [fourthStrength]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, fourthStrength, Fin.sum_univ_castSucc]
    simp only [designs, history_succ, probes_follow, probes_last, fourthStrength, infoStep]
    rw [← pow_mul]

theorem fourth_summable (hw : HarmonicOrder (H.infoStep X ω)) :
    Summable (fun i => H.infoStep X ω i ^ 2) := by
  obtain ⟨_, _, C, _, hh⟩ := hw
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide))
  apply Summable.of_norm_bounded_eventually_nat (hs.mul_left (C ^ 2))
  filter_upwards [hh] with i hi
  have hu := (le_div_iff₀' (by positivity : (0 : ℝ) < i + 1)).mpr hi.2
  rw [Real.norm_of_nonneg (sq_nonneg _), Nat.cast_add_one, ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) hu 2

theorem sublinear_of_harmonic (hw : HarmonicOrder (H.infoStep X ω)) :
    SublinearFourth (H.designs X ω) := by
  refine SublinearFourth.of_bounded (growing_of_harmonic hw)
    ⟨∑' i, H.infoStep X ω i ^ 2, fun n => ?_⟩
  rw [fourth_path]
  exact (fourth_summable hw).sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem Typical.info_top (h : H.Typical X ω) : Tendsto (H.infoPath X ω) atTop atTop :=
  h.approx.strength_top

theorem Typical.origin_estimate (h : H.Typical X ω) (hf : SublinearFourth (H.designs X ω))
    (k m : ℕ) :
    ∀ᶠ n in atTop,
      let b := H.infoPath X ω n
      let s := H.scorePath 0 X n ω ^ 2
      let l := log (H.timePath X n ω)
      let x := originDirect b (H.directPath X n ω)
      let y := originLatent b (H.latentPath X n ω)
      ∃ e, min (l ^ m) s - e ≤ x ∧ x ≤ s + e ∧ min (l ^ m) s - e ≤ y ∧ y ≤ s + e ∧
        l ^ k * e < 1 := by
  filter_upwards [h.approx.origin_accuracy hf k m] with n hn
  exact ⟨_, hn⟩

end Rati.SLT.DiscountProbe.ProbePlan
