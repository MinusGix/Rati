/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagNeighborhood

/-!
# The price of marking both bit values

A spread-out flag can bias a charge at a collision. Its entropy off the
collision is higher by enough to pay for that bias. The lower bound
comes from the curvature of the channel information.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- Distance from an extreme flag, measured in conditional probability.
This is twice the correlation times the smaller marked bit mass. -/
def spread := corr n * (E.size - |E.bias|)

theorem spread_nonneg : 0 ≤ E.spread :=
  mul_nonneg (corr_pos n).le (sub_nonneg.mpr E.bias_le)

theorem chance_edge (i : I) :
    E.chance i = (1-corr n) * E.swap.size + E.swap.spread ∨
    E.chance i = (1+corr n) * E.swap.size - E.swap.spread := by
  have a : |E.chance i - E.swap.size| = corr n * |E.swap.bias| := by
    rw [chance,marked_chance,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos (corr_pos n),
      unit_spin,mul_one]
  unfold spread
  rcases le_total (E.chance i) E.swap.size with e | e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at a
    exact Or.inl (by linarith only [a])
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at a
  exact Or.inr (by linarith only [a])

private theorem split_atom (x u : ℝ) :
    (negMulLog ((1-u)*x) + negMulLog ((1+u)*x)) / 2 =
      negMulLog x - x * signal u := by
  rw [negMulLog_mul,negMulLog_mul,signal]
  unfold negMulLog
  ring

private theorem spread_cost {x u : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 4))
    (hu : u ∈ Icc 0 (corr n)) :
    side n.p (2*x) + corr n/2 * (x*(corr n-u)) ≤
      (binEntropy ((1-u)*x) + binEntropy ((1+u)*x)) / 2 := by
  have c := signal_gap hu.1 (corr_lt n) hu.2
  have g : corr n/2 * (corr n-u) ≤ signal (corr n) - signal u := by
    linarith only [c,mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have f : ConcaveOn ℝ (Icc (0 : ℝ) 1) negMulLog :=
    concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc _ _)
  have z := Converse.concentrate f
    (show 0 ≤ 1-(1+corr n)*x from (miss_pos n ⟨hx.1.le,hx.2⟩).le)
    (show 1-(1-corr n)*x ≤ 1 from sub_le_self _
      (mul_nonneg (sub_pos.mpr (corr_lt n)).le hx.1.le))
    (x := 1-(1-u)*x) (y := 1-(1+u)*x)
    (by linarith only [mul_nonneg (add_nonneg (corr_pos n).le hu.1) hx.1.le])
    (by linarith only [mul_le_mul_of_nonneg_right hu.2 hx.1.le]) (by ring)
  rw [side_eq]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith only [z,split_atom x u,split_atom x (corr n),mul_le_mul_of_nonneg_left g hx.1.le]

theorem average_chance :
    E.x.marginal.p.expect (fun i => binEntropy (E.chance i)) =
      (binEntropy (E.swap.size - corr n * |E.swap.bias|) +
        binEntropy (E.swap.size + corr n * |E.swap.bias|)) / 2 := by
  let f (b : Bool) := binEntropy (E.swap.size + corr n * NoisyParity.sign b * E.swap.bias)
  have t (i : I) : binEntropy (E.chance i) = f (E.x.bit i) := by
    rw [chance,marked_chance]
    rfl
  simp_rw [t]
  rw [fair_mean]
  simp only [f,NoisyParity.sign,Bool.false_eq_true,↓reduceIte,mul_neg,mul_one,neg_mul]
  rcases le_total 0 E.swap.bias with e | e
  · rw [abs_of_nonneg e,add_comm (binEntropy _),sub_eq_add_neg]
  rw [abs_of_nonpos e,mul_neg,sub_neg_eq_add]

theorem spread_lower (hy : E.swap.size ∈ Ioc (0 : ℝ) (1 / 4)) :
    side n.p (2*E.swap.size) + corr n/2 * E.swap.spread ≤
      E.x.marginal.p.expect (fun i => binEntropy (E.chance i)) := by
  let u := corr n * |E.swap.bias| / E.swap.size
  have e : u*E.swap.size = corr n * |E.swap.bias| := div_mul_cancel₀ _ hy.1.ne'
  have d : u ∈ Icc 0 (corr n) :=
    ⟨div_nonneg (mul_nonneg (corr_pos n).le (abs_nonneg _)) hy.1.le,
      (div_le_iff₀ hy.1).mpr (mul_le_mul_of_nonneg_left E.swap.bias_le (corr_pos n).le)⟩
  rw [average_chance,show E.swap.spread = E.swap.size*(corr n-u) by
    unfold spread; linarith only [e]]
  have g := spread_cost hy d
  rw [sub_mul,one_mul,e,add_mul,one_mul,e] at g
  exact g

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
