/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SymmetricEntropyBounds

/-! # The sharp range under a sum of KL divergences

Compared with a center-first constraint, the extra KL term
reduces the available increase by at most a subexponential
factor and lifts the lower bound by at most a constant.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}
open Switch
variable {T X R : ℕ → ℝ} {u v z b : ℝ}

theorem symmetric_range (ht : Tendsto T atTop atTop)
    (hp : LogRate T X x) (hx : x < 0) (hr : LogRate T R b) (hb : b < 0)
    (hd : ProtectedRate T (fun n => reduced (X n) (R n)) u v) :
    SharpRange T (fun n => symmetric (X n) (R n)) (reverseCap X R) u v (max x b) := by
  have he := reverse_range ht hp hx hr hb hd
  have hs := small_mass ht hp hx
  obtain ⟨L, hl, hc⟩ := he.cover
  have hd' : ProtectedRate T (fun n => jointLow (X n) (R n)) u v :=
    hd.larger ht (one_le_exp_iff.mpr zero_le_two) ((hp.positive.and hr.positive).mono
      fun _ hn => jointLow_bounds hn.1 hn.2.le)
  have hu := hr.div ((LogRate.fixed ht zero_lt_two).add (hp.neg_log ht hx) ht)
  rw [max_self, sub_zero] at hu
  have hh : LogRate T (fun n => jointHigh (X n) (R n)) (max x b) := hp.maximum hu ht
  refine ⟨he.upper, he.negative, ⟨L, hl, ?_⟩, ⟨_, _, hd', hh, ?_⟩⟩
  · filter_upwards [hc, hs] with n hn hh'
    exact ⟨hn.1, (symmetric_subset hh'.1 _).trans hn.2⟩
  filter_upwards [hs, hr.positive, small_mass ht hu hb] with n hn h₁ h₂
  obtain ⟨ha, hj⟩ := jointLow_mem hn.1 hn.2 h₁.le
  obtain ⟨hk, hm⟩ := jointHigh_mem hn.1 h₁.le h₂.2
  exact ⟨ha.1.1.le, hj.trans hm, ha, hk⟩

variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {w : W} {σ : ProbabilityMeasure W}
open LawFamily

theorem symmetric_iff (hw : (σ : Measure W) {w} = 0) {p : unitInterval}
    (hp : p.val ∈ Ioo (0 : ℝ) 1) (q : unitInterval) (hr : 0 ≤ r) :
    InformationTheory.klDiv (spikeSlab w q σ : Measure W) (spikeSlab w p σ : Measure W) +
    InformationTheory.klDiv (spikeSlab w p σ : Measure W) (spikeSlab w q σ : Measure W)
      ≤ ENNReal.ofReal r ↔ q.val ∈ symmetric p.val r := by
  have he (hq : q.val ∈ Ioo (0 : ℝ) 1) :
      InformationTheory.klDiv (spikeSlab w q σ : Measure W) (spikeSlab w p σ : Measure W) +
      InformationTheory.klDiv (spikeSlab w p σ : Measure W) (spikeSlab w q σ : Measure W)
        ≤ ENNReal.ofReal r ↔ divergence q.val p.val + divergence p.val q.val ≤ r := by
    have ha := spike_kl_finite hw q hp
    have hb := spike_kl_finite hw p hq
    rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) hr,
      ENNReal.toReal_add ha hb, spike_kl hw q hp, spike_kl hw p hq]
    rfl
  constructor
  · intro h
    have hq := ((reverse_iff hw hp q hr).mp ((le_add_of_nonneg_left bot_le).trans h)).1
    exact ⟨hq, (he hq).mp h⟩
  exact fun h => (he h.1).mpr h.2

end Rati.SLT.BinaryEntropy
