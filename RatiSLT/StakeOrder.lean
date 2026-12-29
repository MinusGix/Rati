/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MonotoneSwitch

/-! # Larger stakes protect the endpoint on more records

The optimal decision is monotone in the endpoint premium
on every record with positive endpoint probability. Strict
comparison of stakes handles arbitrary choices at ties.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

theorem optimal_exists (P : unitInterval → ProbDist A ℝ) (B U w : ℝ) :
    ∃ f, Optimal P f B U w := by
  classical
  obtain ⟨f, _, hf⟩ := Finset.exists_min_image Finset.univ
    (fun g => loss P g B U w) Finset.univ_nonempty
  exact ⟨f, fun g => hf g (Finset.mem_univ _)⟩

theorem gain_strict (hp : 0 < P 0 i) (B w : ℝ) (hu : a < U) :
    gain P B a w i < gain P B U w i := by
  unfold gain
  have h := mul_lt_mul_of_pos_right (exp_lt_exp.mpr hu) hp
  linarith only [h]

theorem Optimal.stake (hf : Optimal P f B U w) (hg : Optimal P g B a w)
    (hc : ∀ i, Continuous fun u => P u i)
    (hp : 0 < P 0 i) (hu : a < U) (hi : g i = true) : f i = true := by
  cases he : f i with
  | true => rfl
  | false =>
    have hh := ((hg.gain_sign hc i).2 hi).trans_lt (gain_strict hp B w hu)
    exact False.elim (hh.not_ge ((hf.gain_sign hc i).1 he))

theorem Optimal.weaker (hf : Optimal P f B U w)
    (hc : ∀ i, Continuous fun u => P u i) (hp : ∀ i, 0 < P 0 i) (hu : a ≤ U) :
    ∃ g, Optimal P g B a w ∧ ∀ v, miss (P v) f ≤ miss (P v) g := by
  rcases hu.eq_or_lt with rfl|hu
  · exact ⟨f, hf, fun _ => le_rfl⟩
  obtain ⟨g, hg⟩ := optimal_exists P B a w
  refine ⟨g, hg, fun v => (P v).expect_mono fun i => ?_⟩
  cases hi : g i with
  | false => simp; split <;> norm_num
  | true => simp [hf.stake hg hc (hp i) hu hi]

end Rati.SLT.Switch
