/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountShuffle
import Rati.Learning.StationaryRatio

/-!
# What two distinct coin biases force a record to retain

The likelihood ratio between two interior biases strictly increases
with the count. Sharing one label across different counts would
therefore make the two original word laws impossible to restore.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

variable {Y : Type*} [Fintype Y] {n : ℕ} {P Q : ProbDist Bool ℝ}

def tally (w : Word n) : Fin (n+1) :=
  ⟨ones w, Nat.lt_succ_of_le (by
    simpa [ones] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => w i = true))⟩

theorem all_tallies (n : ℕ) : Function.Surjective (tally (n:=n)) := by
  intro k
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s:=Finset.univ (α:=Fin n)) (show k.val ≤ _ by simpa using Nat.le_of_lt_succ k.isLt)
  refine ⟨fun i => decide (i ∈ s), Fin.ext ?_⟩
  simp [tally,ones,hs]

theorem ratio_strict (hp : 0 < P true) (hq : 0 < Q false) (hlt : P true < Q true)
    {w v : Word n} (hl : ones w < ones v) :
    Q.iid n w / P.iid n w < Q.iid n v / P.iid n v := by
  have hf : Q false < P false := by
    have hu := P.sum_eq_one
    have hv := Q.sum_eq_one
    rw [Fintype.sum_bool] at hu hv
    linarith
  have hp' := hq.trans hf
  let a := Q true / P true
  let b := Q false / P false
  have hb : 0 < b := div_pos hq hp'
  have hi : 1 < a / b := (one_lt_div hb).mpr
    (((div_lt_one hp').mpr hf).trans ((one_lt_div hp).mpr hlt))
  have he (x : Word n) : Q.iid n x / P.iid n x = b^n * (a/b)^ones x := by
    have hk := Nat.le_of_lt_succ (tally x).isLt
    change ones x ≤ n at hk
    rw [word_law,word_law,mul_div_mul_comm,← div_pow,← div_pow]
    change a ^ ones x * b ^ (n - ones x) = _
    rw [div_pow a b, show b^n = b^(n-ones x) * b^(ones x) by rw [← pow_add,Nat.sub_add_cancel hk]]
    field_simp
  rw [he,he]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hi hl) (pow_pos hb _)

/-- A randomized record retains the count when positive probabilities
of a shared label force the same count. -/
def Retains (K : Channel (Word n) Y ℝ) :=
  ∀ ⦃w v y⦄, 0 < K w y → 0 < K v y → tally w = tally v

def Restores (K : Channel (Word n) Y ℝ) (D : Channel Y (Word n) ℝ)
    (P : ProbDist Bool ℝ) :=
  ((P.iid n).bind K.kernel).bind D.kernel = P.iid n

theorem equal_level (hp : 0 < P true) (hq : 0 < Q false) (hlt : P true < Q true)
    {w v : Word n} (e : Q.iid n w / P.iid n w = Q.iid n v / P.iid n v) :
    tally w = tally v :=
  Fin.ext (le_antisymm
    (le_of_not_gt fun l => (ratio_strict hp hq hlt l).ne e.symm)
    (le_of_not_gt fun l => (ratio_strict hp hq hlt l).ne e))

theorem reference_pos (hp : 0 < P true) (hq : 0 < Q false) (hlt : P true < Q true)
    (w : Word n) : 0 < P.iid n w := by
  have hf : 0 < P false := by
    have hu := P.sum_eq_one
    have hv := Q.sum_eq_one
    rw [Fintype.sum_bool] at hu hv
    linarith
  rw [word_law]
  positivity

theorem retains_of_two (hp : 0 < P true) (hq : 0 < Q false) (hlt : P true < Q true)
    (K : Channel (Word n) Y ℝ) (D : Channel Y (Word n) ℝ)
    (hP : Restores K D P) (hQ : Restores K D Q) : Retains K := by
  intro w v y hw hv
  exact equal_level hp hq hlt (Channel.shared_ratio K D (reference_pos hp hq hlt) hP hQ hw hv)

/-- Even the decoder used in the two tests works unchanged for
any new bias. It can only move words within a count level. -/
theorem same_decoder (hp : 0 < P true) (hq : 0 < Q false) (hlt : P true < Q true)
    {K : Channel (Word n) Y ℝ} {D : Channel Y (Word n) ℝ}
    (hP : Restores K D P) (hQ : Restores K D Q) (R : ProbDist Bool ℝ) : Restores K D R := by
  let T := D.comp K
  rw [Restores,ProbDist.bind_assoc] at hP hQ ⊢
  change (P.iid n).bind T.kernel = _ at hP
  change (Q.iid n).bind T.kernel = _ at hQ
  change (R.iid n).bind T.kernel = _
  ext v
  have h := reference_pos hp hq hlt (n:=n)
  apply mul_left_cancel₀ (h v).ne'
  calc
    _ = ((P.iid n).bind T.kernel) v * R.iid n v := by
      rw [bind_apply,bind_apply,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases ((T w).nonneg v).eq_or_lt with he|he
      · rw [← he]
        ring
      have e : ones w = ones v := congrArg Fin.val (equal_level hp hq hlt
        (Channel.stationary_ratio T h hP hQ he))
      simp only [word_law,e]
      ring
    _ = _ := by rw [hP]

end Rati.Learning.CountSimulation
