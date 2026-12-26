/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityHiddenFlags
import Rati.Condensation.ParitySilencePenalty
import Rati.Condensation.ParityFlagWindows

/-!
# Bootstrapping the two flag budgets

The positive part of each excess is paid by collisions and hidden
flags. The latter are paid by the joint gain, which is proportional to
the sum of the two positive parts. This closes a scalar inequality even
for masks with arbitrarily many atoms.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

open Priority

/-- The information needed for localization, symmetric in the axes. -/
structure Competitive : Prop where
  first : E.singleton ≤ pinScore n
  second : E.swap.singleton ≤ pinScore n
  cap : E.size + E.swap.size ≤ 0.14
  budget : joint n.p (2*E.size) (2*E.swap.size) +
    (1 / 2 + log (1 - (E.size + E.swap.size)))*E.erasure ≤ pinScore n

variable {E}
theorem Competitive.swap (a : E.Competitive) : E.swap.Competitive := by
  refine ⟨a.second,a.first,?_,?_⟩
  · rw [add_comm]
    exact a.cap
  rw [joint_swap,add_comm E.swap.size,erasure_swap]
  exact a.budget

variable {s C H K c : ℝ}

theorem erasure_price {s : ℝ} (b : E.size + E.swap.size ≤ s) (hi : s < 1)
    (low : c ≤ 1 / 2 + (1 - (1 - s)⁻¹)) :
    c ≤ 1 / 2 + log (1 - (E.size + E.swap.size)) := by
  have p := sub_pos.mpr hi
  exact low.trans (add_le_add_right ((one_sub_inv_le_log_of_pos p).trans
    (log_le_log p (sub_le_sub_left b 1))) _)

private theorem extra (h : High n) (w : Window s C H K) (a : E.singleton ≤ pinScore n)
    (hy : E.swap.size ≤ s) :
    max (E.swap.size - pinMass n) 0 ≤ C * E.size * E.swap.size + H * E.hiddenMass := by
  have p := add_nonneg (mul_nonneg (mul_nonneg w.c E.size_nonneg) E.swap.size_nonneg)
    (mul_nonneg w.h E.hiddenMass_nonneg)
  apply max_le _ p
  rcases E.swap.size_nonneg.eq_or_lt with z | pos
  · exact (sub_nonpos.mpr (z.symm.trans_le h.pinMass_pos.le)).trans p
  exact w.extra h E.size_nonneg ⟨pos,hy⟩ E.hiddenMass_nonneg
    ((E.singleton_cost h ⟨pos,hy.trans w.range.2⟩).trans a)

namespace Competitive
variable (a : E.Competitive) (h : High n)
include a h

theorem estimates (w : Window s C H K) (hx : E.size ≤ s) (hy : E.swap.size ≤ s)
    (price : c ≤ 1 / 2 + log (1 - (E.size + E.swap.size))) :
    surplus (pinMass n) E.size E.swap.size ≤ 2*C*E.size*E.swap.size + H*E.erasure ∧
    c * E.erasure ≤ K/12 * surplus (pinMass n) E.size E.swap.size := by
  constructor
  · rw [surplus]
    have b : max (E.size - pinMass n) 0 ≤ C * E.swap.size * E.size + H * E.swap.hiddenMass :=
      extra h w a.second hx (E := E.swap)
    linarith only [b,extra h w a.first hy,mul_le_mul_of_nonneg_left E.hidden_total w.h]
  have u := joint_surplus h.pin (pinMass_eq n)
    ⟨h.pinMass_pos,h.pinMass_unit.2.trans w.range.1⟩ hx hy (w.range.2.trans (by norm_num)) w.gain
  linarith only [a.budget,u,mul_le_mul_of_nonneg_right price E.erasure_nonneg,
    mul_le_mul_of_nonneg_right h.cap
      (mul_nonneg w.k (surplus_nonneg (pinMass n) E.size E.swap.size))]

private theorem outer :
    surplus (pinMass n) E.size E.swap.size ≤ 5 * (E.size + E.swap.size)^2 := by
  obtain ⟨b,d⟩ := a.estimates h outer_window (by linarith only [a.cap,E.swap.size_nonneg])
    (by linarith only [a.cap,E.size_nonneg])
    (erasure_price (c := 1/3) a.cap (by norm_num) (by norm_num))
  linarith only [b,d,sq_nonneg (E.size-E.swap.size),mul_nonneg E.size_nonneg E.swap.size_nonneg]

theorem middle_sum : E.size + E.swap.size ≤ 0.05 := by
  by_contra! lo
  linarith only [a.outer h,le_surplus (pinMass n) E.size E.swap.size,h.pinMass_small,a.cap,
    mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr a.cap),lo]

private theorem middle :
    surplus (pinMass n) E.size E.swap.size ≤ 1.425 * (E.size + E.swap.size)^2 := by
  have m := a.middle_sum h
  obtain ⟨b,d⟩ := a.estimates h middle_window (by linarith only [m,E.swap.size_nonneg])
    (by linarith only [m,E.size_nonneg])
    (erasure_price (c := 0.44) m (by norm_num) (by norm_num))
  linarith only [b,d,sq_nonneg (E.size-E.swap.size),mul_nonneg E.size_nonneg E.swap.size_nonneg]

theorem inner_sum : E.size + E.swap.size ≤ 0.04 := by
  have k := pow_le_pow_left₀ (add_nonneg E.size_nonneg E.swap.size_nonneg) (a.middle_sum h) 2
  linarith only [a.middle h,k,le_surplus (pinMass n) E.size E.swap.size,h.pinMass_small]

theorem inner : E.size ≤ 0.02 := by
  have k := pow_le_pow_left₀ (add_nonneg E.size_nonneg E.swap.size_nonneg) (a.inner_sum h) 2
  have l := a.middle h
  unfold surplus at l
  linarith only [l,k,h.pinMass_small,le_max_left (E.size-pinMass n) 0,
    le_max_right (E.swap.size-pinMass n) 0]

theorem tight :
    surplus (pinMass n) E.size E.swap.size ≤ 4.8 * E.size * E.swap.size ∧
    E.erasure ≤ 0.94 * E.size * E.swap.size := by
  obtain ⟨b,d⟩ := a.estimates h inner_window (a.inner h) (a.swap.inner h)
    (erasure_price (c := 0.45) (a.inner_sum h) (by norm_num) (by norm_num))
  constructor <;> linarith only [b,d,mul_nonneg E.size_nonneg E.swap.size_nonneg]

theorem sum_relative : E.size + E.swap.size ≤ 2.11 * pinMass n := by
  have k := mul_le_mul_of_nonneg_right (a.inner_sum h) (add_nonneg E.size_nonneg E.swap.size_nonneg)
  linarith only [(a.tight h).1,k,sq_nonneg (E.size-E.swap.size),h.pinMass_pos,
    le_surplus (pinMass n) E.size E.swap.size]

theorem above : E.size - pinMass n ≤ 3.5 * pinMass n ^ 2 := by
  have k := pow_le_pow_left₀ (add_nonneg E.size_nonneg E.swap.size_nonneg) (a.sum_relative h) 2
  have b : max (E.size - pinMass n) 0 ≤
      1.72 * E.swap.size * E.size + 1.44 * E.swap.hiddenMass :=
    extra h inner_window a.second (a.inner h) (E := E.swap)
  linarith only [b,k,le_max_left (E.size-pinMass n) 0,E.hidden_total,E.hiddenMass_nonneg,
    (a.tight h).2,sq_nonneg (E.size-E.swap.size),sq_nonneg (pinMass n)]

end Competitive

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
