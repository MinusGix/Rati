/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEqualMarks
import Rati.Condensation.ParityRareStability
import Rati.Condensation.ParityPinnedMinimum

/-!
# Sharp savings near independence

Write I for the report information and let r (1 - log r) = I.
The optimal saving over the constant message differs from 2 I r by
at most 128 I r². Even two identical binary masks with the same mark
probability achieve the lower estimate. No table certificate is used.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Priority

variable (n : Noise)

/-- Saving over the constant shared message, in nats. -/
def saving := information n - optimum n

theorem saving_nonneg : 0 ≤ saving n :=
  sub_nonneg.mpr ((optimum_bounds n).2.trans (min_le_right _ _))

theorem weak_of_high (high : 31 / 64 ≤ n.p) : corr n ≤ 1 / 32 := by
  unfold corr
  linarith

theorem scale_small (high : 31 / 64 ≤ n.p) : scale n ≤ 1 / 1024 :=
  (scale_le n).trans (info_small (weak_of_high n high))

/-- The converse covers the optimum over all finite independent masks,
all private slots, all shared labels and all finite random extensions. -/
theorem saving_upper (high : 31 / 64 ≤ n.p) :
    saving n ≤ 2 * information n * scale n * (1 + 64 * scale n) := by
  obtain ⟨U,V,_,_,μ,ν,f,_,_,dec,eq⟩ := optimum_attained n
  obtain ⟨I,J,_,_,x,y,s,_,_,le⟩ := Axis.reduce_model (law n μ ν).push_id dec
  have h := le.trans_eq eq
  have pos := info_pos n
  have p := (scale_mem n).1
  rw [saving]
  rcases le_or_gt (information n) (optimum n) with k | k
  · exact (sub_nonpos.mpr k).trans (by positivity)
  obtain ⟨z,_,cap⟩ := RareEvent.table_stability n x y s (weak_of_high n high) (h.trans_lt k)
  linarith only [cap,h,(RareEvent.away n x y s z).error_nonneg]

/-- A finite bracket, including the cost of using the explicit equal marks. -/
theorem saving_bounds (high : 31 / 64 ≤ n.p) :
    2 * information n * scale n * (1 - 3 * scale n) ≤
        information n - Priority.cost n.p (equalMark n) (equalMark n) ∧
    information n - Priority.cost n.p (equalMark n) (equalMark n) ≤
        information n - pinScore n ∧
    information n - pinScore n ≤ saving n ∧
    saving n ≤ 2 * information n * scale n * (1 + 64 * scale n) := by
  have h : scale n ≤ 1 / 4 := (scale_small n high).trans (by norm_num)
  have u := Ioo_subset_Icc_self (equalMark_mem n h)
  exact ⟨equalMark_gain n h, sub_le_sub_left ((pinScore_minimum n).2 (Or.inr ⟨_,u,_,u,rfl⟩)) _,
    sub_le_sub_left (optimum_le_pinScore n) _, saving_upper n high⟩

theorem saving_lower (high : 31 / 64 ≤ n.p) :
    2 * information n * scale n * (1 - 3 * scale n) ≤ saving n :=
  (pin_gain n ((scale_small n high).trans (by norm_num))).trans
    (sub_le_sub_left (optimum_le_pinScore n) _)

theorem equalMark_gap (high : 31 / 64 ≤ n.p) :
    Priority.cost n.p (equalMark n) (equalMark n) - optimum n ≤
      134 * information n * scale n ^ 2 := by
  obtain ⟨a,_,_,b⟩ := saving_bounds n high
  unfold saving at b
  linarith only [a,b]

theorem pin_gap (high : 31 / 64 ≤ n.p) :
    pinScore n - optimum n ≤ 134 * information n * scale n ^ 2 := by
  have h := saving_upper n high
  rw [saving] at h
  linarith only [h,pin_gain n ((scale_small n high).trans (by norm_num))]

/-- Any deterministic table matching or beating priority admits a pair
of majority flags. Their union predicts every departure from a single
frequent label with this bound on total error probability. -/
theorem near_union (high : 31 / 64 ≤ n.p)
    {I J S : Type} [Fintype I] [Fintype J] [Finite S] (x : Axis I) (y : Axis J)
    (s : I × J → S) (cheap : Axis.cost n x y s ≤ pinScore n) :
    ∃ z, (RareEvent.away n x y s z).mass ≤ 2 * information n ∧
      (RareEvent.away n x y s z).error ≤ 2680 * information n * scale n ^ 2 := by
  have h := scale_small n high
  have g := pin_gain n (h.trans (by norm_num))
  have p := (scale_mem n).1
  have k := info_pos n
  have lt : pinScore n < information n := sub_pos.mp (lt_of_lt_of_le
    (mul_pos (mul_pos (mul_pos two_pos k) p) (by linarith only [h])) g)
  obtain ⟨z,m,cap⟩ := RareEvent.table_stability n x y s (weak_of_high n high) (cheap.trans_lt lt)
  exact ⟨z,m,by linarith only [g,cap,cheap]⟩

end Rati.Condensation.NoisyParity.Masks.Weak
