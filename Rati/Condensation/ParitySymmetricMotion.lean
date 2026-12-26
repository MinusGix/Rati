/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySymmetricRoot
import Rati.Condensation.ParityPeak
import Rati.Condensation.ParityTrialMove

/-!
# A single monotone comparison of the bit, gate and two marks

The optimal common mark shrinks strictly with noise. So does the
cost of sending both marks in units of the full bit.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set

variable (n : Noise) {m : Noise} {q : ℝ}

theorem balanced_half : balanced n ∈ Icc (0 : ℝ) (1 / 2) :=
  Ioo_subset_Icc_self (balanced_mem n)

theorem balanced_lt_one : balanced n < 1 := by linarith only [(balanced_mem n).2]

theorem balanced_unit : balanced n ∈ Icc (0 : ℝ) 1 :=
  ⟨(balanced_mem n).1.le,(balanced_lt_one n).le⟩

def balancedCost := side n.p (balanced n)

/-- Singleton cost at the symmetric pin, measured in units of the
conditional entropy of a complete bit. -/
def relativeCost := balancedCost n / binEntropy n.p

theorem entropy_pos : 0 < binEntropy n.p := binEntropy_pos n.pos (by linarith [n.small])

private theorem growth_pos (up : n.p < m.p) : 0 < binEntropy m.p - binEntropy n.p :=
  sub_pos.mpr (binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨m.pos.le,by linarith [m.small]⟩ up)

theorem balanced_strict (up : n.p < m.p) : balanced m < balanced n := by
  have h := balanced_half n
  have k := left_noise up.le (q := 0) ⟨le_rfl,zero_le_one⟩ (balanced_unit n)
  rw [left_zero,left_zero] at k
  have drop := joint_noise_drop up.le h h
  have e := mul_pos (show 0 < 1-balanced n-balanced n by linarith only [(balanced_mem n).2])
    (growth_pos n up)
  apply (balance_sign m (balanced_unit n)).2.2.mp
  rw [imbalance]
  linarith only [k,drop,e,balanced_joint n]

/-- The entropy of a random mark dominates its share of the full entropy. -/
theorem side_share (h : q ∈ Icc (0 : ℝ) 1) : q * binEntropy n.p ≤ side n.p q := by
  have step {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
      q * binEntropy p ≤ binEntropy (p*q) := by
    have a := strictConcave_binEntropy.concaveOn.2 hp (left_mem_Icc.mpr zero_le_one)
      h.1 (sub_nonneg.mpr h.2) (by ring)
    simpa [smul_eq_mul,mul_comm] using a
  have b := step (p := 1-n.p) ⟨by linarith [n.small],sub_le_self _ n.pos.le⟩
  rw [binEntropy_one_sub] at b
  unfold side
  linarith only [step (p := n.p) ⟨n.pos.le,by linarith [n.small]⟩,b]

/-- Normalization by the bit cost gives strict monotonicity on the
full noise interval. -/
theorem relative_strict (up : n.p < m.p) : relativeCost m < relativeCost n := by
  have step := side_rises m (balanced_half m) (balanced_half n) (balanced_strict n up)
  have a := (carry_trial up.le (balanced_half n) (balanced_half n)).2.2.1
  have h : balancedCost m < balancedCost n +
      balanced n * (binEntropy m.p - binEntropy n.p) := by
    unfold balancedCost
    linarith only [step,a]
  have k : balanced n * binEntropy n.p ≤ balancedCost n := side_share n (balanced_unit n)
  apply (div_lt_div_iff₀ (entropy_pos m) (entropy_pos n)).mpr
  linarith only [mul_lt_mul_of_pos_right h (entropy_pos n),
    mul_le_mul_of_nonneg_right k (growth_pos n up).le]

theorem continuous_balanced {P : Type} [TopologicalSpace P] (f : P → Noise)
    (hf : Continuous fun x => (f x).p) : Continuous (fun x => balanced (f x)) := by
  let g : P → Icc (0 : ℝ) 1 := fun x => ⟨balanced (f x),balanced_unit _⟩
  have eq : Function.graph g = {w : P × Icc (0 : ℝ) 1 | imbalance (f w.1) w.2 = 0} := by
    ext ⟨x,y⟩
    rw [Function.mem_graph,mem_ofPred_eq]
    constructor
    · rintro rfl
      exact balanced_zero _
    intro e
    exact Subtype.ext ((balance_sign _ y.2).2.1.mp e).symm
  have c : Continuous g := by
    rw [continuous_iff_isClosed_graph,eq]
    have hc := hf.comp (continuous_fst (Y := Icc (0 : ℝ) 1))
    exact isClosed_eq (by unfold imbalance joint side left entropy second; fun_prop)
      continuous_const
  exact c.subtype_val

theorem continuous_cost {P : Type} [TopologicalSpace P] (f : P → Noise)
    (hf : Continuous fun x => (f x).p) : Continuous (fun x => balancedCost (f x)) := by
  have h := continuous_balanced f hf
  unfold balancedCost side
  fun_prop

theorem continuous_relative {P : Type} [TopologicalSpace P] (f : P → Noise)
    (hf : Continuous fun x => (f x).p) : Continuous (fun x => relativeCost (f x)) :=
  (continuous_cost f hf).div (binEntropy_continuous.comp hf) (fun _ => (entropy_pos _).ne')

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
