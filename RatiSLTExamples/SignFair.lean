/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignStopping
import RatiSLT.BinaryReflection
import RatiSLTExamples.StoppingBound

/-!
# How long must a safe sign decision wait?

Even if the speed is known, allowing both signs arbitrarily close
to zero forces a positive probability of never deciding on a fair
stream. The lower bound then applies at every alternative.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SignTest

open Rati.Learning Classification BinaryEvidence Waiting SpeedBand CompactSpeed
open MeasureTheory Filter Set
open scoped Topology

variable {D : Decision Bool Bool} {b δ : ℝ}

theorem say_fair (hs : SafeAt D δ b) (z : Bool) :
    (streamLaw 0).real (gives D z).ever ≤ δ := by
  let E := gives D z
  refine le_of_tendsto (E.deadline_limit (streamLaw 0)) (Eventually.of_forall fun n => ?_)
  let w (t : ℝ) := encodePair (-sign z * t, b)
  have hw : Continuous w := by unfold w encodePair; fun_prop
  have h0 : law (w 0) = streamLaw 0 := by
    rw [show w 0 = encodePair (0,b) by simp [w],law_encode]
    change streamLaw (path 0 b) = streamLaw 0
    congr 1
    funext i
    simp [path]
  rw [← h0]
  have he := ((prefix_continuous n {a | E.byTime n a}).comp hw).tendsto 0
  refine le_of_tendsto (he.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
  have hp : 0 < t := ht
  have hq : t < 1 := ht'
  have ha : |-sign z * t| ≤ 1 := by
    cases z <;> simp [sign,abs_of_pos hp,hq.le]
  have hn : -sign z * t ≠ 0 := by cases z <;> simp [sign,hp.ne']
  have hz : z ≠ positive (-sign z * t) := by
    cases z <;> simp [positive,sign,hp,hp.le]
  change (law (encodePair (-sign z * t,b))).real (E.deadline n) ≤ δ
  rw [law_encode]
  refine le_trans (measureReal_mono ((E.deadline_subset n).trans
    (E.ever_mono ?_))) (hs _ ha hn)
  exact fun _ _ h => ⟨_,h,hz⟩

theorem fair_bound (hs : SafeAt D δ b) :
    (streamLaw 0).real D.answers.ever ≤ 2 * δ := by
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (say_fair hs true) (say_fair hs false)))
  rintro s ⟨n,hn⟩
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hn
  cases z
  · exact Or.inr ⟨n,hz⟩
  exact Or.inl ⟨n,hz⟩

theorem safe_lower (hs : SafeAt D δ b) (hδ : δ < 1 / 2) (u : ℕ → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * Real.exp (-Waiting.cost u n) ≤ tail u D.answers n :=
  Waiting.tail_lower u ((fair_bound hs).trans_lt (by linarith))

end Rati.SLT.DiscountProbe.Ages.SignTest
