/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRisk

/-!
# Continuous choices across finitely many price gaps

The purchase fraction ramps from zero to one across the missing
interval. Each cell can sell only the fraction of the sale budget
left by earlier cells. Remove an earliest cell recursively, breaking
same-day ties arbitrarily. This keeps all reads causal and controls
the total sale budget even on prices inside the gaps.
-/

namespace Rati.LogicalInduction.Compact.Risk.Attack

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ}

abbrev Gates (Φ : Type*) := ℕ × Φ → ExpressibleFeature Φ ℚ

structure Masks (S : Finset (ℕ × Φ)) (D : ℕ → Φ → Set ℚ) (d : ℕ × Φ → ℚ)
    (c : ℕ × Φ → ℚ) (f : Gates Φ) : Prop where
  rank : ∀ i ∈ S, (f i).rank ≤ i.1
  unit : ∀ (P : Market Φ ℚ) i, i ∈ S → 0 ≤ (f i).eval P ∧ (f i).eval P ≤ 1
  buy : ∀ (P : Market Φ ℚ) i, i ∈ S → (f i).eval P ≠ 0 → P i.1 i.2 ≤ 1
  sell : ∀ (P : Market Φ ℚ) i, i ∈ S → (f i).eval P ≠ 1 → 1 - P i.1 i.2 < c i
  edge : ∀ P, Fits D P → ∀ i ∈ S,
    (f i).eval P = 0 ∨ (f i).eval P = 1 ∧ d i ≤ 1 - P i.1 i.2

theorem masks {u : ℕ × Φ → ℚ} (holes : ∀ i ∈ S, Hole (D i.1 i.2) (u i) (d i)) :
    ∃ f, Masks S D d u f := by
  classical
  choose! r pos wide small gap using holes
  let f : Gates Φ := fun i => .ctsIndGtFeature (r i - d i)
    (.sub (.const 1) (.price i.1 i.2)) (.const (d i))
  have eq (P : Market Φ ℚ) (i : ℕ × Φ) :
      (f i).eval P = ctsIndGt (r i - d i) (1 - P i.1 i.2) (d i) := by
    simp [f, ExpressibleFeature.eval]
  have low (P : Market Φ ℚ) i (hi : i ∈ S) (le : 1 - P i.1 i.2 ≤ d i) :
      (f i).eval P = 0 := (eq P i).trans (ctsIndGt_eq_zero_of_le (sub_pos.mpr (wide i hi)) le)
  have high (P : Market Φ ℚ) i (hi : i ∈ S) (le : r i ≤ 1 - P i.1 i.2) :
      (f i).eval P = 1 := (eq P i).trans
    (ctsIndGt_eq_one_of_ge (sub_pos.mpr (wide i hi)) (by linarith only [le]))
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    simp [f, ExpressibleFeature.rank_ctsIndGtFeature, ExpressibleFeature.rank]
  · intro P i _
    rw [eq]
    exact ⟨ctsIndGt_nonneg .., ctsIndGt_le_one ..⟩
  · intro P i hi ne
    exact le_of_not_gt fun lt => ne (low P i hi (by linarith only [lt, pos i hi]))
  · intro P i hi ne
    exact lt_of_not_ge fun le => ne (high P i hi ((small i hi).le.trans le))
  intro P fit i hi
  rcases le_or_gt (1 - P i.1 i.2) (d i) with le | lt
  · exact Or.inl (low P i hi le)
  exact Or.inr ⟨high P i hi (gap i hi _ (fit _ _) lt), lt.le⟩

structure Sales (S : Finset (ℕ × Φ)) (f g : Gates Φ) : Prop where
  rank : ∀ i ∈ S, (g i).rank ≤ i.1
  nonneg : ∀ (P : Market Φ ℚ) i, i ∈ S → 0 ≤ (g i).eval P
  off : ∀ (P : Market Φ ℚ) i, i ∈ S → (f i).eval P = 1 → (g i).eval P = 0
  mass : ∀ P, ∑ i ∈ S, (g i).eval P ≤ 1
  first : ∀ P, (∀ i ∈ S, (f i).eval P = 0 ∨ (f i).eval P = 1) →
    (∀ i ∈ S, (f i).eval P = 1) ∨ ∃ i ∈ S, (f i).eval P = 0 ∧ (g i).eval P = 1

variable {f g : Gates Φ} {i : ℕ × Φ}

private theorem prepend [DecidableEq Φ] (fresh : i ∉ S) (early : ∀ j ∈ S, i.1 ≤ j.1)
    (rk : (f i).rank ≤ i.1) (unit : ∀ P, 0 ≤ (f i).eval P ∧ (f i).eval P ≤ 1)
    (old : Sales S f g) : ∃ h, Sales (insert i S) f h := by
  let h : Gates Φ := fun j =>
    if j = i then .sub (.const 1) (f i) else .mul (f i) (g j)
  have here : h i = .sub (.const 1) (f i) := ite_eq_left rfl
  have tail j (hj : j ∈ S) : h j = .mul (f i) (g j) :=
    ite_eq_right (show j ≠ i from fun eq => fresh (eq ▸ hj))
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | rest
    · rw [here, ExpressibleFeature.rank_sub]
      exact max_le (Nat.zero_le _) rk
    rw [tail j rest]
    exact max_le (rk.trans (early j rest)) (old.rank j rest)
  · intro P j hj
    rcases mem_insert.mp hj with rfl | rest
    · simp [here, ExpressibleFeature.eval, (unit P).2]
    rw [tail j rest]
    exact mul_nonneg (unit P).1 (old.nonneg P j rest)
  · intro P j hj one
    rcases mem_insert.mp hj with rfl | rest
    · simp [here, ExpressibleFeature.eval, one]
    simp [tail j rest, ExpressibleFeature.eval, old.off P j rest one]
  · intro P
    have eq : ∑ j ∈ S, (h j).eval P = (f i).eval P * ∑ j ∈ S, (g j).eval P := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by rw [tail j hj]; rfl
    rw [sum_insert fresh, eq, here, ExpressibleFeature.eval_sub, ExpressibleFeature.eval]
    linarith only [mul_le_mul_of_nonneg_left (old.mass P) (unit P).1]
  intro P binary
  rcases binary i (mem_insert_self ..) with zero | one
  · exact Or.inr ⟨i, mem_insert_self .., zero, by simp [here, ExpressibleFeature.eval, zero]⟩
  rcases old.first P (fun j hj => binary j (mem_insert_of_mem hj)) with full | ⟨j, hj, a, b⟩
  · exact Or.inl fun j hj => (mem_insert.mp hj).elim (fun eq => eq.symm ▸ one) (full j)
  exact Or.inr ⟨j, mem_insert_of_mem hj, a, by simp [tail j hj, ExpressibleFeature.eval, one, b]⟩

theorem sales (rk : ∀ i ∈ S, (f i).rank ≤ i.1)
    (unit : ∀ P, ∀ i ∈ S, 0 ≤ (f i).eval P ∧ (f i).eval P ≤ 1) :
    ∃ g, Sales S f g := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty | active
    · subst S
      exact ⟨fun _ => .const 0, by simp, by simp, by simp, by simp, by simp⟩
    obtain ⟨i, hi, early⟩ := exists_min_image S Prod.fst active
    obtain ⟨g, old⟩ := ih (S.erase i) (erase_ssubset hi)
      (fun _ hj => rk _ (mem_of_mem_erase hj)) (fun P _ hj => unit P _ (mem_of_mem_erase hj))
    rw [← insert_erase hi]
    exact prepend (notMem_erase _ _) (fun j hj => early j (mem_of_mem_erase hj))
      (rk i hi) (fun P => unit P i hi) old

end Rati.LogicalInduction.Compact.Risk.Attack
