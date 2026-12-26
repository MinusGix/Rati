/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityGainWindow

/-!
# Bounds near the two parity crossings

The gate budget grows by at least 0.825 times the change in noise.
A cheaper record must give one label mass at least 0.69.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Rise
open Real Set Weak Priority TwoReader Rati.Condensation.Bracket

/-- An interval containing both the unrestricted crossing and the
crossing for ordered tests on a common binary law. -/
def Window (n : Noise) := n.p ∈ Icc (0.15895 : ℝ) 0.16011

variable {n m : Noise}

theorem Window.entropy (h : Window n) :
    binEntropy n.p ∈ Icc (0.43792 : ℝ) 0.4399 := by
  have l : Holds ⟨0.43792,0.43792⟩ ((0.43792 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have r : Holds ⟨0.4399,0.4399⟩ ((0.4399 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have a := l.lt (binary_spec (show (0.15895 : ℚ) ∈ Ioo 0 1 by decide +kernel)) (by decide +kernel)
  have b := (binary_spec (show (0.16011 : ℚ) ∈ Ioo 0 1 by decide +kernel)).lt r (by decide +kernel)
  have s : n.p ∈ Icc (0 : ℝ) 2⁻¹ := ⟨n.pos.le,by linarith [n.small]⟩
  have lo := binEntropy_strictMonoOn.monotoneOn (by norm_num) s h.1
  have hi := binEntropy_strictMonoOn.monotoneOn s (by norm_num) h.2
  norm_num at a b lo hi ⊢
  exact ⟨a.le.trans lo,hi.trans b.le⟩

theorem Window.room (h : Window n) : 0.0331 ≤ information n - 0.22 := by
  unfold information
  linarith only [ln_two.1,h.entropy.2]

theorem Window.budget (h : Window n) : n.target = binEntropy n.p / 2 :=
  min_eq_left (by linarith only [ln_two.1,h.entropy.2])

theorem Window.price (h : Window n) :
    binEntropy ((1 - n.p) / 2) - binEntropy n.p ≤ 0.5777 * ((1 - n.p) / 2) := by
  have e : Holds ⟨0.68047,0.68047⟩ ((0.68047 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have l := (binary_spec (show (0.420525 : ℚ) ∈ Ioo 0 1 by decide +kernel)).lt e (by decide +kernel)
  norm_num at l
  have a := binEntropy_strictMonoOn.monotoneOn
    (show (1-n.p)/2 ∈ Icc (0 : ℝ) 2⁻¹ from
      ⟨by linarith only [h.2],by linarith only [n.pos]⟩)
    (show (0.420525 : ℝ) ∈ Icc 0 2⁻¹ by norm_num) (by linarith only [h.1])
  linarith only [l,a,h.entropy.1,h.2]

private theorem mass_limit {x : ℝ} (pos : 0 < x) (low : -log x ≤ 0.44)
    (upper : binEntropy (1 - x) ≤ 0.44 + 0.5777 * (1 - x)) : 1 - x ≤ 0.31 := by
  have e : Holds ⟨-0.44,-0.44⟩ ((-0.44 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have l := (ln_spec (show (0 : ℚ) < 0.64 by decide +kernel)).lt e (by decide +kernel)
  norm_num at l
  have a := (log_le_log_iff (by norm_num : (0 : ℝ) < 0.64) pos).mp (by linarith only [l,low])
  by_contra! big
  have k := GainWindow.line 0.31 0.36 0.44 0.5777 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (1 - x)
    (by norm_num at big a ⊢; constructor <;> linarith)
  norm_num at k upper
  exact k.not_ge upper

/-- An explicit witness of the closed concentration condition.
Using a world as witness makes this invariant under label changes. -/
def Heavy {E S : Type} [Fintype E] (n : Noise) (ρ : Law E) (s : E → S) : Prop :=
  ∃ w, exp (-binEntropy n.p) ≤ ρ.mass s (s w)

theorem Heavy.range {E S : Type} [Fintype E] {ρ : Law E} {s : E → S}
    (h : Heavy n ρ s) : Heavy n ρ (Set.rangeFactorization s) := by
  obtain ⟨w,e⟩ := h
  refine ⟨w,e.trans_eq (Finset.sum_congr rfl ?_)⟩
  intro i _
  have a : Set.rangeFactorization s i = Set.rangeFactorization s w ↔ s i = s w := by
    simp [Set.rangeFactorization]
  by_cases p : s i = s w
  · rw [ite_eq_left p,ite_eq_left (a.mpr p)]
  rw [ite_eq_right p,ite_eq_right (p ∘ a.mp)]

theorem heavy_of_lt {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
    {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) {s : E → S}
    (cheap : objective ρ (fun i => obs i ∘ proj) s < n.target) : Heavy n ρ s := by
  rw [objective,Noise.target,lt_min_iff,max_lt_iff,max_lt_iff] at cheap
  obtain ⟨w,low⟩ := common_label push s (by linarith only [cheap.1.1.1,cheap.1.1.2])
  exact ⟨w,(le_log_iff_exp_le (ρ.mass_pos s w)).mp (by linarith only [low])⟩

/-- A bound on the combined singleton budget and the two possible
gain slopes upgrades a surprise bound to a sharper mass bound. -/
theorem concentrate {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
    {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) {s : E → S} {w : E}
    (low : -log (ρ.mass s (s w)) ≤ 0.44)
    (small : ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) ≤ 0.44)
    (report : 2 * (log 2 - binEntropy n.p) ≤ 0.5777)
    (gate : binEntropy ((1 - n.p) / 2) - binEntropy n.p ≤ 0.5777 * ((1 - n.p) / 2)) :
    1 - ρ.mass s (s w) ≤ 0.31 ∧ ρ.H s ≤ 0.62 := by
  classical
  let z := s w
  have rate := gain_rate push s z report gate
  unfold gain at rate
  have cost : ρ.H s ≤ 0.44 + 0.5777 * (1 - ρ.mass s z) := by
    linarith only [rate,small]
  have rare : 1 - ρ.mass s z ≤ 0.31 := by
    apply mass_limit (ρ.mass_pos s w) low
    let c := fun e => decide (s e = z)
    have prob : ρ.mass c true = ρ.mass s z := by simp [Law.mass,c]
    have read : Function.FactorsThrough c s := by intro u v eq; simp [c,eq]
    exact le_trans (by simpa [Law.H_binary,prob,binEntropy_one_sub] using ρ.H_mono read) cost
  exact ⟨rare,by linarith only [cost,rare]⟩

/-- At the gate budget a sufficiently frequent label must actually
have mass at least 0.69. This bounds the entropy of the whole label
even with arbitrary hidden randomization. -/
theorem Window.concentration {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
    {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V}
    (h : Window n) (push : ρ.Push (law n μ ν) proj) {s : E → S}
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ n.target) (heavy : Heavy n ρ s) :
    (∃ z, 1 - ρ.mass s z ≤ 0.31) ∧ ρ.H s ≤ 0.62 := by
  rw [objective,h.budget,max_le_iff,max_le_iff] at cheap
  have small := add_le_add cheap.1.1 cheap.1.2
  rw [add_halves] at small
  obtain ⟨w,hw⟩ := heavy
  have low := (le_log_iff_exp_le (ρ.mass_pos s w)).mpr hw
  have a := concentrate push (s := s) (w := w) (by linarith only [low,h.entropy.2])
    (by linarith only [small,h.entropy.2]) (by linarith only [h.entropy.1,ln_two.2]) h.price
  exact ⟨⟨s w,a.1⟩,a.2⟩

end Rati.Condensation.NoisyParity.Masks.Rise
