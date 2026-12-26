/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagUnpaid
import Rati.Condensation.ParityFlagMarkedCost

/-!
# Joint prices with collision rebates

On the marked rectangle the full price U+τ is only needed for
a nonsilent agreement. Two missed charges there require the extra
joint contribution Q. All other entries are cheaper.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

/-- L is the surcharge on stray announcements. H is the discount
on a missed charge after reserving τ for the first payment. -/
structure Intersection (p K U τ H Q L : ℝ) (A B : Side) : Prop where
  base : K + log (2 * (1 - p)) + L ≤ A.base + B.base
  zero : H ≤ U
  off : 2 * p * (K + log (2 * p) + A.off + B.off) + H ≤ U
  on : 2 * (1 - p) * (K + log (2 * (1 - p)) + A.on + B.on) ≤ U + τ
  unpaid : 2 * (1 - p) * (K + log (2 * (1 - p)) + A.on + B.on) + H ≤ U + Q

namespace Marked

open Cells

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] {θ c : ℝ}
    (F : Marked n I J S θ c)
    {K U τ H Q L : ℝ} {A B : Side}

def outside (w : I × J) :=
  (1 - mark F.E θ w.1) * (1 - mark F.E.swap θ w.2) * F.E.d w

def stray := F.E.P.expect F.outside

theorem outside_nn (w : I × J) : 0 ≤ F.outside w :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr (mark_mem _ _ _).2)
    (sub_nonneg.mpr (mark_mem _ _ _).2)) (F.E.d_mem w).1

theorem stray_nn : 0 ≤ F.stray := mean_nonneg _ F.outside_nn

theorem stray_le : F.E.mass - F.x - F.y ≤ F.stray := by
  have a (w : I × J) : F.E.d w - mark F.E θ w.1 - mark F.E.swap θ w.2 ≤ F.outside w := by
    unfold outside mark
    split_ifs <;> linarith only [(F.E.d_mem w).2]
  have b := F.E.P.expect_mono a
  rw [ProbDist.expect_sub,ProbDist.expect_sub,RareEvent.mean_fst,RareEvent.mean_snd] at b
  exact b

private theorem rebate_cell (h : Intersection n.p K U τ H Q L A B) (w : I × J) :
    F.E.ratio w * (F.E.d w * (K + log (F.E.ratio w) + credit F.E A w + credit F.E B w)) +
      (τ + H) * F.neither w.1 w.2 ≤ U + τ + Q * F.uncovered w.1 w.2 := by
  by_cases e : F.hit w.1 w.2
  · have a : F.E.x.bit w.1 = F.E.y.bit w.2 := e.2
    have b : F.E.d w = 1 := e.1
    have r : F.E.ratio w = 2 * (1 - n.p) := by simp [RareEvent.ratio,cell,a]; ring
    simp only [r,credit,b,a,uncovered,e,↓reduceIte,one_mul]
    rcases F.asks_binary w.1 w.2 with x|x <;> rcases F.swap.asks_binary w.2 w.1 with y|y <;>
      simp only [neither,x,y] <;> linarith only [h.on,h.unpaid]
  have x : F.asks w.1 w.2 = 0 := (F.asks_binary _ _).resolve_right
    (fun a => e ((F.asks_one _ _).mp a).1)
  have y : F.swap.asks w.2 w.1 = 0 := (F.swap.asks_binary _ _).resolve_right
    (fun a => e ((F.swap_hit _ _).mp ((F.swap.asks_one _ _).mp a).1))
  simp only [uncovered,e,↓reduceIte,neither,x,y,sub_zero,mul_one,mul_zero,add_zero]
  rcases F.E.binary w with d|d
  · rw [d,zero_mul,mul_zero]
    linarith only [h.zero]
  have ne : F.E.x.bit w.1 ≠ F.E.y.bit w.2 := fun a => e ⟨d,a⟩
  have r : F.E.ratio w = 2 * n.p := by simp [RareEvent.ratio,cell,ne]; ring
  simp only [r,credit,ne,d,↓reduceIte,one_mul]
  linarith only [h.off]

theorem cell (h : Intersection n.p K U τ H Q L A B) (w : I × J) :
    log (F.E.ratio w) + K * F.E.d w - correction F.E θ (U + τ) w +
      (τ + H) * F.lift F.neither w + L * F.outside w ≤
    (1 - F.E.d w) * log (F.E.ratio w) + paid F.E θ K A B w +
      paid F.E.swap θ K B A w.swap + Q * F.lift F.uncovered w := by
  have l : K + log (F.E.ratio w) + L ≤ A.base + B.base := by
    apply le_trans _ h.base
    exact add_le_add (add_le_add le_rfl (log_le_log (F.E.ratio_pos _)
      ((F.E.ratio_mem _).2.trans (by unfold corr; linarith)))) le_rfl
  have a := mul_le_mul_of_nonneg_left l (F.E.d_mem w).1
  have b : F.E.d w * (K + log (F.E.ratio w) + credit F.E A w + credit F.E B w) +
      (τ + H) * (F.neither w.1 w.2 / F.E.ratio w) ≤ (U + τ) / F.E.ratio w +
      Q * (F.uncovered w.1 w.2 / F.E.ratio w) := by
    have r := F.E.ratio_pos w
    field_simp
    linarith only [F.rebate_cell h w]
  simp only [paid,correction,lift,outside,mark,credit_swap,RareEvent.ratio_swap,
    Prod.fst_swap,Prod.snd_swap,show F.E.swap.d w.swap = F.E.d w by rfl,
    show F.E.swap.swap = F.E by rfl]
  split_ifs <;> linarith only [a,b]

theorem price (h : Intersection n.p K U τ H Q L A B) :
    information n + K * F.E.mass - F.x * F.y * (U + τ) + (τ + H) * F.missed +
      L * F.stray ≤
    F.E.P.expect (fun w => (1 - F.E.d w) * log (F.E.ratio w)) +
      F.E.P.expect (paid F.E θ K A B) + F.E.swap.P.expect (paid F.E.swap θ K B A) +
      Q * F.unpaid := by
  have a := F.E.P.expect_mono (F.cell h)
  simp only [ProbDist.expect_add,ProbDist.expect_sub,ProbDist.expect_const_mul,F.E.mean_info,
    mean_correction,F.lift_box] at a
  rw [RareEvent.mean_swap]
  exact a

end Marked

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
