/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreDelay

/-!
# No computable blend even if each weight stream stops

A program can ask for arbitrarily much mass in one row, as a
computable function of the row number. A positive computable
coefficient would pay for at least a unit on a block as long as
its denominator. The private first date also recovers each
coefficient from the blended weight stream.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_mono evaln_complete)
open scoped Groups.Program

namespace Delay

variable {i j k n t m : ℕ} {a : ℕ → ℚ}

theorem reads (a : ℕ → ℚ) (i j : ℕ) :
    blend a weights (Nat.pair i j) = a i * weights i (Nat.pair i j) := by
  have mem : i ∈ range (Nat.pair i j + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.left_le_pair ..))
  exact sum_eq_single_of_mem i mem fun k _ ne => by simp [weights, ne]

theorem recover (a : ℕ → ℚ) (i : ℕ) : blend a weights (Nat.pair i 0) = a i := by
  rw [reads]
  simp [weights, pulse]

theorem computable_coefficients (h : Computable (blend a weights)) : Computable a :=
  (h.comp (Primrec₂.natPair.comp .id (.const 0)).to_comp).of_eq (recover a)

/-- There is an arbitrarily late row with the requested block length. -/
theorem request {length : ℕ → ℕ} (alg : Computable length) (N : ℕ) :
    ∃ i ≥ N, ∃ b, ∀ j ∈ Ico b (b + length i), weights i (Nat.pair i j) = 1 := by
  obtain ⟨prog, eq⟩ := Code.exists_code.mp (Partrec.nat_iff.mp alg)
  let i := Nat.pair (Encodable.encode prog) N
  have out : length i ∈ (ofNat Code i.unpair.1).eval i := by
    have decoded : ofNat Code i.unpair.1 = prog := by simp [i, ofNat_encode]
    rw [decoded, eq]
    simp
  obtain ⟨k, hit⟩ := evaln_complete.mp out
  exact ⟨i, Nat.right_le_pair .., block (k := k) (Option.mem_def.mp hit)⟩

private theorem large (p : Positive a) {length : ℕ → ℕ} (alg : Computable length)
    (N : ℕ) : ∃ i ≥ N, ∃ n, (length i : ℚ) * a i ≤
      ∑ t ∈ range n, blend a weights t := by
  obtain ⟨i, late, b, good⟩ := request alg N
  let S := Ico b (b + length i)
  let F := S.image (Nat.pair i)
  let n := F.sup id + 1
  have sub : F ⊆ range n := fun _ ht => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) ht))
  have eq : ∑ t ∈ F, blend a weights t = (length i : ℚ) * a i := by
    unfold F
    rw [sum_image (fun _ _ _ _ h => (Nat.pair_eq_pair.mp h).2)]
    have each (j) (mem : j ∈ S) : blend a weights (Nat.pair i j) = a i := by
      rw [reads, good j mem, mul_one]
    rw [sum_congr rfl each]
    simp [S, nsmul_eq_mul]
  refine ⟨i, late, n, eq.symm.trans_le ?_⟩
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (p.valid valid _).1

/-- Even an eventual computable bound on the reciprocal is impossible. -/
theorem divergence (p : Positive a) {d : ℕ → ℕ} (alg : Computable d)
    (lower : ∀ i ≥ n, 1 ≤ (d i : ℚ) * a i) : ¬ FiniteCost (blend a weights) := by
  rintro ⟨_, B, cap⟩
  obtain ⟨M, gt⟩ := exists_nat_gt B
  have code : Computable (fun i => M * d i) :=
    Primrec.nat_mul.to_comp.comp (.const _) alg
  obtain ⟨i, late, x, le⟩ := large p code n
  rw [Nat.cast_mul, mul_assoc] at le
  exact gt.not_ge ((le_mul_of_one_le_right (Nat.cast_nonneg _) (lower i late)).trans
    (le.trans (cap x)))

theorem no_computable (p : Positive a) (alg : Computable a) :
    ¬ FiniteCost (blend a weights) := by
  refine divergence (n := 0) p (Groups.Program.den_prim.to_comp.comp alg) fun i _ => ?_
  rw [mul_comm, Rat.mul_den_eq_num]
  have pos := Rat.num_pos.mpr (p.pos i)
  exact_mod_cast (show (1 : ℤ) ≤ (a i).num by omega)

theorem exact_gap :
    (∃ a, Positive a ∧ FiniteCost (blend a weights)) ∧
    ∀ a, Positive a → FiniteCost (blend a weights) → ¬ Computable (blend a weights) := by
  constructor
  · obtain ⟨a, p, ok⟩ := basis.mixture valid
    have unit : UnitRange (fun _ => (1 : ℚ)) := fun _ => ⟨zero_le_one, le_rfl⟩
    exact ⟨a, p, by simpa [Pass] using (ok _ unit).mpr (accepts_all unit)⟩
  exact fun _ p cost comp => no_computable p (computable_coefficients comp) cost

end Delay

end Score

end Rati.LogicalInduction.Compact
