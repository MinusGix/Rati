/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ForwardEntropyRange

/-! # Sharp effective bounds when the reference is first in KL

When the budget divided by the reference mass has order T,
the lower rate moves by its exact coefficient. When that
quotient grows faster, the decision cutoff becomes binding.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}
open Switch
variable {T X R : ℕ → ℝ} {u v z b : ℝ}

def reduced (p r : ℝ) := p * exp (-(r / p))

def reverseCap (X R : ℕ → ℝ) (n : ℕ) := 2 * (X n + R n)

theorem reverse_range (ht : Tendsto T atTop atTop)
    (hp : LogRate T X x) (hx : x < 0) (hr : LogRate T R b) (hb : b < 0)
    (hd : ProtectedRate T (fun n => reduced (X n) (R n)) u v) :
    SharpRange T (fun n => reverse (X n) (R n)) (reverseCap X R) u v (max x b) := by
  have hs := small_mass ht hp hx
  let L := fun n => X n * exp (-(R n / X n) - 1)
  have hl : ProtectedRate T L u v := by
    refine hd.constant_factor ht (one_le_exp_iff.mpr zero_le_one) ?_
    filter_upwards [hp.positive] with n hn
    unfold L reduced
    refine ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hn.le, ?_⟩
    rw [mul_left_comm, ← exp_add, show 1 + (-(R n / X n) - 1) = -(R n / X n) by ring]
  refine ⟨(hp.add hr ht).mul_fixed ht zero_lt_two, max_lt hx hb, ⟨L, hl, ?_⟩,
    ⟨_, _, hd, hp.maximum (hr.div_fixed ht zero_lt_two) ht, ?_⟩⟩
  · filter_upwards [hs] with n hn
    exact ⟨mul_nonneg hn.1.1.le (exp_pos _).le, fun _ h =>
      ⟨reverse_lower hn.1 h.1 h.2, reverse_upper hn.1 h.1 h.2⟩⟩
  filter_upwards [hs, hr.positive, (hr.vanishes ht hb).eventually_lt_const one_pos]
    with n hn he hh
  have ha : 0 < reduced (X n) (R n) := mul_pos hn.1.1 (exp_pos _)
  have hl : reduced (X n) (R n) ≤ X n := mul_le_of_le_one_right hn.1.1.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg he.le hn.1.1.le)))
  exact ⟨ha.le, hl.trans (le_max_left _ _),
    ⟨⟨ha, hl.trans_lt hn.1.2⟩, reverse_reduce hn.1 he.le⟩,
    ⟨⟨lt_max_of_lt_left hn.1.1, max_lt hn.1.2 (by linarith)⟩, reverse_raise hn.1 he.le hh.le⟩⟩

theorem reduced_rate (ht : Tendsto T atTop atTop) (hp : LogRate T X x)
    (hs : Tendsto (fun n => R n / X n / T n) atTop (𝓝 a)) (u : ℝ) :
    ProtectedRate T (fun n => reduced (X n) (R n)) u (max (x - a) (-u)) := by
  refine LogRate.protectedRate ⟨hp.positive.mono fun _ hn => mul_pos hn (exp_pos _),
    (hp.limit.sub hs).congr' ?_⟩ ht _
  filter_upwards [hp.positive] with n hn
  simp only [log_mul hn.ne' (exp_pos _).ne', log_exp, add_div, neg_div,
    sub_eq_add_neg]

theorem reduced_floor (ht : Tendsto T atTop atTop) (hp : LogRate T X x)
    (hs : Tendsto (fun n => R n / X n / T n) atTop atTop) (u : ℝ) :
    ProtectedRate T (fun n => reduced (X n) (R n)) u (-u) := by
  apply ProtectedRate.of_small ht
  filter_upwards [hs.eventually (eventually_ge_atTop (x + 1 + u)), hp.positive,
    hp.limit.eventually_lt_const (lt_add_one _), ht.eventually (eventually_gt_atTop 0)]
    with n hn he hl ha
  rw [le_div_iff₀ ha] at hn
  rw [div_lt_iff₀ ha] at hl
  rw [reduced, ← log_le_iff_le_exp (mul_pos he (exp_pos _)), log_mul he.ne' (exp_pos _).ne',
    log_exp]
  linarith only [hl, hn]

end Rati.SLT.BinaryEntropy
