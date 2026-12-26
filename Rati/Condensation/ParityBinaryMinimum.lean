/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryAttainment

/-!
# The common binary minimum at every noise

The gate and two ordered marks of equal probability give the entire
answer, even over hidden randomization. The scalar root also determines
which common laws can attain the minimum above the crossing.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool}

/-- The exact minimum over all common binary laws, all finite
extensions and every decodable family of records. -/
theorem binary_value_all (n : Noise) : commonValue Bool n.p = value n := by
  obtain ⟨ν,e,_⟩ := common_minimum n Bool
  obtain ⟨_,_,_,_,_,s,_,push,_,eq⟩ := fixed_minimum n ν ν
  rw [raw_worst] at eq
  exact le_antisymm (common_le_diagonal n) ((Binary.converse push s).trans_eq (eq.trans e))

/-- A single equation on [0,1] evaluates the unconstrained record
problem. Its zero is unique by `Diagonal.unique_bias`. -/
theorem binary_root {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (root : slack n q = 0) :
    commonValue Bool n.p = side n.p q := by
  rw [binary_value_all,(sign_bias n hq).2.1.mp root,side_bias]

/-- Before the crossing and at the tie every common law can use the
gate. Strictly above the crossing one of its atoms is forced. -/
theorem binary_optimal_all_iff :
    fixedValue n μ μ = commonValue Bool n.p ↔ n.p ≤ crossing.p ∨ ∃ b, μ.p b = bias n := by
  obtain ⟨_,_,low⟩ := common_minimum n Bool
  have le := low Bool μ le_rfl
  rcases le_or_gt n.p crossing.p with p|p
  · have e := binary_no_saving (p.trans_eq binaryOnset_eq_crossing.symm)
    exact iff_of_true ((fixed_bounds n μ μ).2.trans_eq e.symm |>.antisymm le) (Or.inl p)
  rw [or_iff_right p.not_ge]
  constructor
  · intro e
    obtain ⟨_,_,_,_,_,_,_,push,_,eq⟩ := fixed_minimum n μ μ
    rw [raw_worst,e,binary_value_all] at eq
    exact (Binary.fit p push eq.le).1
  rintro ⟨b,h⟩
  obtain ⟨u,hu⟩ := atom_hasEvent μ b
  refine le_antisymm ((fixed_le (law n μ μ).push_id (raw_decodes obs (priority u u))).trans_eq ?_)
    le
  change worst (law n μ μ) obs (raw obs (priority u u)) = _
  rw [Priority.worst_eq,hu,h,binary_value_all]
  exact (Diagonal.optimal_iff n p.le (Ioo_subset_Icc_self (bias_mem n))).mpr rfl

/-- At most two atoms on each side, with the same law. -/
theorem binary_minimum {U E : Type} [Fintype U] [Fintype E] {ν : Law U}
    {ρ : Law E} {proj : E → World U U} {Y : Finset Bool → Type}
    {a : (B : Finset Bool) → E → Y B} (size : Fintype.card U ≤ 2)
    (push : ρ.Push (law n ν ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a) :
    value n ≤ worst ρ (fun i => obs i ∘ proj) a := by
  rw [← binary_value_all]
  exact common_le Bool (by simpa using size) push dec

/-- All budgets on the number of outcomes of a common law.
The two sides sample that law independently. -/
theorem common_by_size (n : Noise) (U : Type) [Fintype U] [Nonempty U] :
    commonValue U n.p =
      if Fintype.card U ≤ 1 then n.target
      else if Fintype.card U = 2 then value n
      else optimum n := by
  obtain ⟨ν,eq,small⟩ := common_minimum n U
  split
  next h =>
    let : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp h
    exact eq.symm.trans (trivial_masks n ν ν)
  split
  next h =>
    obtain ⟨α,e,k⟩ := common_minimum n Bool
    rw [← binary_value_all]
    exact le_antisymm ((small Bool α (by simp [h])).trans_eq e)
      ((k U ν (by simp [h])).trans_eq eq)
  exact (common_eq_iff n U).mpr (Or.inr (by omega))

end Rati.Condensation.NoisyParity.Masks
