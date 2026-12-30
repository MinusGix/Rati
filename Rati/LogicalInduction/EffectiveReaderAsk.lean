/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReader

/-!
# Freezing today's Boolean answers

Take the union of the questions of the first `n + 1` readers. Fix
one dense answer pattern before seeing today's proposed quote. An
arbitrarily small change to a discount in the chosen interval realizes
all the promised answers. A common tolerance controls the error in
profit for each registered reader.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

open Finset

variable {S : Finset ι} {x ε : ℚ} {n i : ℕ}

noncomputable def Thick.label (rich : Thick test c) (S : Finset ι) : Finset ι :=
  (rich S).choose

/-- The endpoints also admit approximations from within the interval. -/
theorem Thick.approx (rich : Thick test c) (pos : 0 < c) (S : Finset ι)
    (nn : 0 ≤ x) (le : x ≤ c) (small : 0 < ε) :
    ∃ d : ℚ, 0 < d ∧ d < c ∧ pattern test S d = rich.label S ∧ |d - x| ≤ ε := by
  have h : max 0 (x-ε) < min c (x+ε) :=
    max_lt (lt_min pos (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨l, left, rest⟩ := exists_between h
  obtain ⟨u, gap, right⟩ := exists_between rest
  obtain ⟨lpos, lx⟩ := max_lt_iff.mp left
  obtain ⟨uc, ux⟩ := lt_min_iff.mp right
  obtain ⟨d, dl, du, ans⟩ := (rich S).choose_spec l u lpos gap uc
  exact ⟨d, lpos.trans dl, du.trans uc, ans, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- A prefix of the enumeration of readers shares one finite set of questions. -/
noncomputable def joint (a : ℕ → Reader ι Φ) (n : ℕ) (h : Fin n → Φ → ℚ) : Finset ι := by
  classical
  exact (range (n+1)).biUnion fun i => (a i).ask n h

/-- Select the order list by the promised answers, independently of
today's proposed price vector. -/
noncomputable def menu (a : ℕ → Reader ι Φ) (rich : Thick test c) (n : ℕ)
    (h : Fin n → Φ → ℚ) (i : ℕ) : DayStrategy Φ ℚ := by
  classical
  exact (a i).orders n h ((rich.label (joint a n h)).filter fun j => j ∈ (a i).ask n h)

theorem menu_rank (a : ℕ → Reader ι Φ) (rich : Thick test c) (n : ℕ)
    (h : Fin n → Φ → ℚ) (i : ℕ) : (menu a rich n h i).rank ≤ n := (a i).rank n h _

theorem menu_eq (a : ℕ → Reader ι Φ) (rich : Thick test c)
    (h : Fin n → Φ → ℚ) (le : i ≤ n) (d : ℚ)
    (ans : pattern test (joint a n h) d = rich.label (joint a n h)) :
    (a i).orders n h (pattern test ((a i).ask n h) d) = menu a rich n h i := by
  classical
  rw [menu, ← ans]
  apply congrArg
  ext j
  simp only [pattern, mem_filter]
  exact ⟨fun v => ⟨⟨mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le le), v.1⟩, v.2⟩,
    v.1⟩, fun v => ⟨v.2, v.1.2⟩⟩

/-- Budget for one candidate order list. -/
noncomputable def variation (s : DayStrategy Φ ℚ) : ℚ := s.lip + s.l1Bound

theorem variation_nn (s : DayStrategy Φ ℚ) : 0 ≤ variation s :=
  add_nonneg s.lip_nonneg s.l1Bound_nonneg

noncomputable def radius (n : ℕ) (book : ℕ → DayStrategy Φ ℚ) : ℚ :=
  (1/2 : ℚ)^n / (1 + ∑ i ∈ range (n+1), variation (book i))

theorem radius_pos (n : ℕ) (book : ℕ → DayStrategy Φ ℚ) : 0 < radius n book :=
  div_pos (by positivity) (add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun _ _ => variation_nn _))

theorem radius_le (book : ℕ → DayStrategy Φ ℚ) (le : i ≤ n) :
    variation (book i) * radius n book ≤ (1/2 : ℚ)^n := by
  let f (j : ℕ) := variation (book j)
  have nn (j : ℕ) (_ : j ∈ range (n+1)) : 0 ≤ f j := variation_nn _
  have pos := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg nn)
  have cap : f i ≤ 1 + ∑ j ∈ range (n+1), f j :=
    (single_le_sum nn (mem_range.mpr (Nat.lt_succ_of_le le))).trans
      (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_right cap (radius_pos n book).le).trans
    (mul_div_cancel₀ _ pos.ne').le

noncomputable def tolerance (a : ℕ → Reader ι Φ) (rich : Thick test c) (n : ℕ)
    (h : Fin n → Φ → ℚ) : ℚ := radius n (menu a rich n h)

theorem tolerance_pos (a : ℕ → Reader ι Φ) (rich : Thick test c)
    (n : ℕ) (h : Fin n → Φ → ℚ) : 0 < tolerance a rich n h := radius_pos ..

end Rati.LogicalInduction.Universal.Effective.Reader
