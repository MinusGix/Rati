/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDiagonal

/-!
# One inverse at the gate budget

The equal-mark crossover has a scalar test at every noise. Its
residual increases at least as fast as the flip entropy.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set

variable (n : Noise) {m : Noise} {x : ℝ}

theorem value_lt_info : value n < log 2 - binEntropy n.p :=
  ((le_value n (mem n)).mp le_rfl).trans_lt
    ((jointAt_strict n (start_mem n) (mem n) (pos n)).trans_eq (jointAt_zero n))

/-- The largest common mark allowed by the gate's singleton budget. -/
def gateMark := firstMark n (binEntropy n.p / 2)

theorem gateMark_spec :
    gateMark n ∈ Icc (0 : ℝ) (1/4) ∧ side n.p (gateMark n) = binEntropy n.p / 2 :=
  ⟨⟨(first_spec n (end_mem n)).1.1,first_cap n (end_mem n)⟩,(first_spec n (end_mem n)).2⟩

theorem gateMark_pos : 0 < gateMark n :=
  (first_zero n).symm.trans_lt (first_strict n (start_mem n) (end_mem n) (budget_pos n))

theorem gateMark_half : gateMark n ∈ Icc (0 : ℝ) (1/2) :=
  Icc_subset_Icc_right (by norm_num : (1:ℝ)/4 ≤ 1/2) (gateMark_spec n).1

theorem gateMark_lt : gateMark n < 1 :=
  (first_spec n (end_mem n)).1.2

/-- The difference between the two costs at the largest allowed mark. -/
def pinning := binEntropy n.p / 2 - jointAt n (binEntropy n.p / 2)

/-- Compare the information about the label in the first reader's
report with the mutual information of the two reports. -/
theorem information :
    pinning n = entropy n.p (gateMark n) (gateMark n) - left n.p (gateMark n) (gateMark n) -
      (log 2 - binEntropy n.p) := by
  change binEntropy n.p / 2 - joint n.p (gateMark n) (gateMark n) = _
  rw [joint,(gateMark_spec n).2]
  ring

theorem value_lt_iff : value n < n.target ↔ 0 < pinning n := by
  rw [Noise.target,lt_min_iff,and_iff_left (value_lt_info n),value_lt n (end_mem n),
    pinning,sub_pos]

theorem gateMark_strict (up : n.p < m.p) : gateMark n < gateMark m := by
  have hx := gateMark_half n
  have growth := (carry_trial up.le hx hx).2.2.1
  have h := binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨m.pos.le,by linarith [m.small]⟩ up
  have hq := (first_spec n (end_mem n)).1
  have lt := mul_lt_mul_of_pos_right (show gateMark n < 1 / 2 by
    linarith only [(gateMark_spec n).1.2]) (sub_pos.mpr h)
  apply lt_of_not_ge
  intro le
  have bad := (first_le_iff m (end_mem m) (Ico_subset_Icc_self hq)).mp le
  change binEntropy m.p / 2 ≤ side m.p (gateMark n) at bad
  linarith only [lt,growth,(gateMark_spec n).2,bad]

/-- The increase in the scalar residual is at least the increase in
flip entropy. Both the mark and noise move the joint cost down. -/
theorem growth (up : n.p ≤ m.p) :
    binEntropy m.p - binEntropy n.p ≤ pinning m - pinning n := by
  rcases up.eq_or_lt with eq|lt
  · have : n = m := by cases n; cases m; cases eq; rfl
    rw [this,sub_self,sub_self]
  have h := binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨m.pos.le,by linarith [m.small]⟩ lt
  have g := gateMark_strict n lt
  have k := joint_lower m (end_mem m) g.le g.le
  have drop := joint_noise_drop lt.le (gateMark_half n) (gateMark_half n)
  have t := mul_le_mul_of_nonneg_right (gateMark_spec n).1.2 (sub_nonneg.mpr h.le)
  change _ ≤ (binEntropy m.p / 2 - jointAt m (binEntropy m.p / 2)) -
    (binEntropy n.p / 2 - joint n.p (gateMark n) (gateMark n))
  linarith only [k,drop,t]

theorem strict (up : n.p < m.p) : pinning n < pinning m := by
  have h := binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨m.pos.le,by linarith [m.small]⟩ up
  exact sub_pos.mp ((sub_pos.mpr h).trans_le (growth n up.le))

theorem continuous_gateMark {P : Type} [TopologicalSpace P] (f : P → Noise)
    (hf : Continuous fun x => (f x).p) : Continuous (fun x => gateMark (f x)) := by
  let g : P → Icc (0 : ℝ) 1 := fun x =>
    ⟨gateMark (f x),(gateMark_spec _).1.1,(gateMark_lt _).le⟩
  have eq : Function.graph g = {w : P × Icc (0 : ℝ) 1 |
      side (f w.1).p w.2 = binEntropy (f w.1).p / 2} := by
    ext ⟨x,y⟩
    rw [Function.mem_graph,mem_ofPred_eq]
    constructor
    · rintro rfl
      exact (gateMark_spec _).2
    intro e
    exact Subtype.ext (le_antisymm ((first_le_iff _ (end_mem _) y.2).mpr e.ge)
      (le_first _ (end_mem _) y.2 e.le))
  have c : Continuous g := by
    rw [continuous_iff_isClosed_graph,eq]
    have hc := hf.comp (continuous_fst (Y := Icc (0 : ℝ) 1))
    exact isClosed_eq (by unfold side; fun_prop) (by fun_prop)
  exact c.subtype_val

theorem continuous_pinning {P : Type} [TopologicalSpace P] (f : P → Noise)
    (hf : Continuous fun x => (f x).p) : Continuous (fun x => pinning (f x)) := by
  have hg := continuous_gateMark f hf
  simp_rw [information]
  unfold entropy second left
  fun_prop

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
