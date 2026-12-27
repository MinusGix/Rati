/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateSymmetric

/-!
# A common symmetric crossover scales deficiency exactly

The part of the guessing curve where experiments can differ
shrinks by the same factor in the horizontal and vertical
directions. Outside this interval all readouts tie.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ) {c : ℝ} (h : c ∈ Icc 0 (1 / 2 : ℝ))

theorem curve_input (t : ℝ) :
    curve (K.comp (symmetric c h)) t = gain K (t - c) (1 - t - c) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [comp_apply,Fintype.sum_bool]
  congr 1
  simp [symmetric]
  ring

theorem gap_input (t : ℝ) :
    gap (K.comp (symmetric c h)) (L.comp (symmetric c h)) (c + (1 - 2 * c) * t) =
      (1 - 2 * c) * gap K L t := by
  have p : 0 ≤ 1 - 2 * c := by linarith only [h.2]
  rw [gap,curve_input,curve_input,add_sub_cancel_left,
    show 1 - (c + (1 - 2 * c) * t) - c = (1 - 2 * c) * (1 - t) by ring,
    gain_scale _ _ _ _ p,gain_scale _ _ _ _ p,← mul_sub]
  rfl

theorem gap_outside {t : ℝ} (e : t ≤ c ∨ 1 - c ≤ t) :
    gap (K.comp (symmetric c h)) (L.comp (symmetric c h)) t = 0 := by
  rw [gap,curve_input,curve_input]
  rcases e with a|a
  · have f : t - c ≤ 0 := sub_nonpos.mpr a
    have g : 0 ≤ 1 - t - c := by linarith only [a,h.2]
    rw [gain_vanish _ f g,gain_vanish _ f g,sub_self]
  have f : -(t - c) ≤ 0 := by linarith only [a,h.2]
  have g : 0 ≤ -(1 - t - c) := by linarith only [a]
  have m := gain_vanish K f g
  have n := gain_vanish L f g
  rw [gain_neg] at m n
  linarith only [m,n]

variable [Nonempty Z]

theorem gap_le_deficiency {t : ℝ} (v : t ∈ Icc 0 1) :
    gap K L t ≤ K.deficiency L := by
  obtain ⟨p,g⟩ := simulates_iff_cut.mp (best_simulation K L).1
  have r (x y : ℝ) : x * y + (1 - x) * y = y := by ring
  exact (gap_le K L v p p fun y => (g y).trans_eq (r _ _).symm).trans_eq (r _ _)

theorem deficiency_le {ε : ℝ} (p : 0 ≤ ε)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, gap K L t ≤ ε) :
    K.deficiency L ≤ ε :=
  simulates_iff_deficiency.mp (simulates_iff_cut.mpr ⟨p,fun _ => e _ (cut_mem K _)⟩)

/-- Both the available and requested channels see the same noisy
version of the state. Arbitrary finite output alphabets are allowed. -/
theorem deficiency_input :
    (K.comp (symmetric c h)).deficiency (L.comp (symmetric c h)) =
      (1 - 2 * c) * K.deficiency L := by
  have s : 0 ≤ 1 - 2 * c := by linarith only [h.2]
  have p := mul_nonneg s (deficiency_nonneg (K := K) (L := L))
  apply le_antisymm
  · apply deficiency_le _ _ p
    intro t _
    by_cases a : t ≤ c ∨ 1 - c ≤ t
    · rwa [gap_outside _ _ _ a]
    push Not at a
    have b : 0 < 1 - 2 * c := by linarith only [a.1,a.2]
    let r := (t - c) / (1 - 2 * c)
    have v : r ∈ Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr a.1.le) s,(div_le_one b).mpr (by linarith only [a.2])⟩
    have e : c + (1 - 2 * c) * r = t := by unfold r; rw [mul_div_cancel₀ _ b.ne']; ring
    rw [← e,gap_input]
    exact mul_le_mul_of_nonneg_left (gap_le_deficiency K L v) s
  rcases s.eq_or_lt with e|b
  · rw [← e,zero_mul]
    exact deficiency_nonneg
  rw [mul_comm,← le_div_iff₀ b]
  apply deficiency_le _ _ (div_nonneg deficiency_nonneg s)
  intro t v
  rw [le_div_iff₀ b,mul_comm,← gap_input K L h]
  exact gap_le_deficiency _ _ ⟨add_nonneg h.1 (mul_nonneg s v.1),
    by linarith only [h.1,mul_le_mul_of_nonneg_left v.2 s]⟩

end Rati.Learning.Channel.TwoState
