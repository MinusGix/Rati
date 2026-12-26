/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinarySolution

/-!
# Optimal value and optimal common bias immediately above the crossing
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Diagonal

variable {n : Noise} {μ : Law Bool}

/-- Through the initial interval of strict improvement, arbitrary finite
records and arbitrary ordered local tests have the same minimum. -/
theorem binary_value (cap : n.p ≤ 0.16011) : commonValue Bool n.p = value n := by
  apply le_antisymm (common_le_diagonal n)
  rcases le_total n.p crossing.p with low|high
  · rw [binary_no_saving (low.trans_eq binaryOnset_eq_crossing.symm)]
    exact le_target n
  obtain ⟨ν,e,_⟩ := common_minimum n Bool
  obtain ⟨_,_,_,_,_,s,_,push,_,eq⟩ := fixed_minimum n ν ν
  rw [raw_worst] at eq
  exact (Binary.lower ⟨high,cap⟩ push s).trans_eq (eq.trans e)

/-- Above the tie, even the bias of a general optimal common binary
encoder is forced, up to which mask atom is named true. -/
theorem binary_optimal_iff (high : crossing.p < n.p) (cap : n.p ≤ 0.16011) :
    fixedValue n μ μ = commonValue Bool n.p ↔ ∃ b, μ.p b = bias n := by
  constructor
  · intro e
    obtain ⟨_,_,_,_,_,s,_,push,_,eq⟩ := fixed_minimum n μ μ
    rw [raw_worst,e,binary_value cap] at eq
    have h := eq.trans_lt ((value_lt_iff n).mpr ((Diagonal.sign n).mpr high))
    exact (Binary.force_atom ⟨high.le,cap⟩ push eq.le (Rise.heavy_of_lt push h)).1
  rintro ⟨b,h⟩
  obtain ⟨_,_,low⟩ := common_minimum n Bool
  obtain ⟨u,hu⟩ := atom_hasEvent μ b
  refine le_antisymm ((fixed_le (law n μ μ).push_id (raw_decodes obs (priority u u))).trans_eq ?_)
    (low Bool μ le_rfl)
  change worst (law n μ μ) obs (raw obs (priority u u)) = _
  rw [Priority.worst_eq,hu,h,binary_value cap]
  exact (Diagonal.optimal_iff n high.le (Ioo_subset_Icc_self (bias_mem n))).mpr rfl

/-- For any finite laws, the same two events of the critical common
probability work all the way to 0.17, with a quantitative saving. -/
theorem critical_saving {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    (x : Weak.HasEvent μ (gateMark crossing)) (y : Weak.HasEvent ν (gateMark crossing))
    (high : crossing.p ≤ n.p) (cap : n.p ≤ 0.17) :
    (1 - 2 * gateMark crossing) * (n.target - crossing.target) ≤
      n.target - fixedValue n μ ν := by
  obtain ⟨u,hu⟩ := x
  obtain ⟨v,hv⟩ := y
  have b := fixed_le (law n μ ν).push_id (raw_decodes obs (priority u v))
  change fixedValue n μ ν ≤ worst (law n μ ν) obs (raw obs (priority u v)) at b
  have z := gateMark_half crossing
  rw [Priority.worst_eq,hu,hv,Diagonal.cost_eq n (Icc_subset_Icc_right (by norm_num) z)] at b
  have e := binEntropy_strictMonoOn.monotoneOn
    ⟨crossing.pos.le,by linarith [crossing.small]⟩ ⟨n.pos.le,by linarith [n.small]⟩ high
  have a := (carry_trial high z z).2.2.1
  have j := joint_noise high z z
  rw [costs_match.1] at a
  rw [costs_match.2] at j
  rw [target_eq n cap,Binary.Anchor.gate]
  rw [le_sub_comm]
  exact b.trans (max_le (by linarith only [a])
    (by linarith only [j,mul_nonneg z.1 (sub_nonneg.mpr e)]))

end Rati.Condensation.NoisyParity.Masks
