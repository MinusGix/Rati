import examples.QuoteLearning
import Rati.LogicalInduction.QuotePair
import Rati.LogicalInduction.QuoteProjection

/-!
# Which correction does the prover use?

Both the least-squares solution and the least-maximum-error solution
prefer Right to Union. Charging an extra 12.5 configured heartbeats
per file for Right separates them. Check a sharp horizon for each
decision under the two update rules.
-/

namespace QuoteChoice

open Rati.LogicalInduction AdaptiveDescent QuoteDescent
open ActivationQuotes QuoteAudit Claim

abbrev A : Fin 2 → Fin 5 → ℚ := panel.pay
abbrev v : Fin 5 → ℚ := panel.read hybrid
abbrev Q := Pair.separation A

def weight : ℚ := 7019944185466287 / 31925357016448214
def least := Pair.blend A weight

theorem size : 0 < Q ∧ Q ≤ 1 := by decide +kernel
theorem interior : 0 ≤ weight ∧ weight ≤ 1 := by decide +kernel
theorem orthogonal : Pair.along A v = weight * Q := by decide +kernel

theorem feasible :
    ∃ w : Fin 2 → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, least j = ∑ i, w i * A i j := by
  refine ⟨![weight, 1-weight], ?_, by decide +kernel, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro j
    rw [Fin.sum_univ_two]
    rfl

theorem normal : Supports A v least := by
  change ∀ i : Fin 2, _
  intro i
  fin_cases i <;> decide +kernel

theorem unique (z : Fin 5 → ℚ)
    (law : ∃ w : Fin 2 → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, z j = ∑ i, w i * A i j)
    (le : energy (fun j => v j - z j) ≤ energy (fun j => v j - least j)) :
    z = least :=
  projection_unique A v least z normal law le

theorem different :
    |v 1 - least 1| > radius ∧
    corrected right < corrected union + 1/40 ∧
    least 3 + 1/40 < least 2 := by decide +kernel

def learned (rule : Blend) (T : ℕ) : Fin 5 → ℚ := (result rule panel hybrid T).2.get

theorem learned_eq (rule : Blend) (T : ℕ) :
    learned rule T = average rule A v 0 T :=
  funext fun j => result_snd rule panel hybrid T j

theorem rate (rule : Blend) (T : ℕ) (pos : 0 < T) :
    energy (fun j => learned rule T j - least j) ≤ 7 / (T : ℚ) := by
  have bound : ∀ j : Fin 5, 0 ≤ least j ∧ least j ≤ 1 := by
    intro j
    fin_cases j <;> decide +kernel
  rw [learned_eq]
  rw [show (7 : ℚ) = (↑(4+1 : ℕ) + 2 : ℚ) by norm_num]
  exact projection_rate rule A v least QuoteLearning.unit.rows bound feasible normal T pos

def margin (x : ℚ) := Pair.blend A x 2 - Pair.blend A x 3

theorem decreasing (x y : ℚ) (h : x ≤ y) : margin y ≤ margin x := by
  have neg : A 0 2 - A 1 2 - (A 0 3 - A 1 3) < 0 := by decide +kernel
  unfold margin Pair.blend
  linarith only [mul_le_mul_of_nonpos_right h neg.le]

/-- A price check at one horizon certifies all later horizons. -/
theorem after (fee : ℚ) (N : ℕ) (positive : 0 < N)
    (wins : fee < margin (Pair.ceiling Q weight N))
    (rule : Blend) (T : ℕ) (later : N ≤ T) :
    learned rule T 3 + fee < learned rule T 2 := by
  obtain ⟨x, _, _, avg, bound, _⟩ :=
    Pair.weight_bound A v rule size interior orthogonal T (positive.trans_le later)
  have h := decreasing x _ (bound.trans (Pair.ceiling_anti size interior.2 positive later))
  rw [learned_eq, avg]
  exact (lt_sub_iff_add_lt'.mp (wins.trans_le h))

/-- The bound is tight under first-row priority. -/
theorem before (fee : ℚ) (N : ℕ)
    (loses : margin (Pair.ceiling Q weight N) < fee)
    (T : ℕ) (positive : 0 < T) (early : T ≤ N) :
    learned .priority T 2 < learned .priority T 3 + fee := by
  obtain ⟨x, _, _, avg, _, tight⟩ :=
    Pair.weight_bound A v .priority size interior orthogonal T positive
  rw [learned_eq, avg, tight rfl]
  have h := decreasing _ _ (Pair.ceiling_anti size interior.2 positive early)
  exact (sub_lt_iff_lt_add'.mp (h.trans_lt loses))

theorem unpriced (rule : Blend) (T : ℕ) (later : 8 ≤ T) :
    learned rule T 3 < learned rule T 2 := by
  simpa using after 0 8 (by decide) (by decide +kernel) rule T later

theorem early (T : ℕ) (pos : 0 < T) (small : T < 8) :
    learned .priority T 2 < learned .priority T 3 := by
  simpa using before 0 7 (by decide +kernel) T pos (Nat.le_of_lt_succ small)

/-- One unit of normalized price represents 500 configured heartbeats
per file. Charging Right an extra 12.5 is a change of 1/40. -/
theorem priced (rule : Blend) (T : ℕ) (later : 429 ≤ T) :
    learned rule T 3 + 1/40 < learned rule T 2 := by
  apply after _ 429 (by decide) _ rule T later
  refine lt_of_lt_of_le ?_ (decreasing _ _ (Pair.ceiling_le size interior.2 429))
  decide +kernel

theorem priced_early (T : ℕ) (pos : 0 < T) (small : T < 429) :
    learned .priority T 2 < learned .priority T 3 + 1/40 := by
  apply before _ 428 _ T pos (Nat.le_of_lt_succ small)
  decide +kernel
end QuoteChoice
