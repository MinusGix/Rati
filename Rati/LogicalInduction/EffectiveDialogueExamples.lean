/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveDialogueCriterion
import Rati.LogicalInduction.EffectiveReaderExamples

/-!
# Two encodings of the same price, three observation models

Equality questions with a separate test at zero and equality questions
only at nonzero rationals both identify the quote uniquely. The latter
admits a possible all-false tape. This single extra stopping obligation
changes the simultaneous existence theorem.
-/

namespace Rati.LogicalInduction.Universal.Effective.Dialogue

open Adaptive Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {A : Set (ι → Bool)} {r : (ι → Bool) → Policy Φ}

open OpenFrontier Finset

/-- Equality testing with the test at zero replaced by constant false. -/
def punctured (i d : ℚ) : Bool := decide (d = i ∧ i ≠ 0)

theorem punctured_injective : Function.Injective (answers punctured) := by
  intro d e eq
  by_cases hd : d = 0
  · by_contra diff
    have he : e ≠ 0 := fun h => diff (hd.trans h.symm)
    simpa [answers, punctured, hd, he, Ne.symm he] using congrFun eq e
  have h := congrFun eq d
  simp [answers, punctured, hd] at h
  exact h.symm

theorem punctured_center : Center punctured 0 1 (answers punctured 0) := by
  intro S l u _ lt _
  let T := insert u (S.filter (l < ·))
  have mem : u ∈ T := mem_insert_self _ _
  obtain ⟨m, hm, least⟩ := T.exists_min_image id ⟨u, mem⟩
  have lm : l < m := (mem_insert.mp hm).elim (fun eq => eq ▸ lt) (fun h => (mem_filter.mp h).2)
  obtain ⟨d, ld, dm⟩ := exists_between lm
  refine ⟨d, ld, dm.trans_le (least u mem), fun i hi => ?_⟩
  have diff : d ≠ i := by
    rintro rfl
    exact dm.not_ge (least d (mem_insert_of_mem (mem_filter.mpr ⟨hi, ld⟩)))
  by_cases h : i = 0 <;> simp [answers, punctured, diff, h, Ne.symm]

theorem punctured_centers : Centers punctured (truthful punctured) :=
  ⟨1, one_pos, le_rfl, fun _ pos _ => ⟨_, truthful_mem le_rfl zero_le_one,
    fun S l u lo => punctured_center S l u (pos.trans lo)⟩⟩

/-- No injective signal can have a dense answer on a nonempty interval. -/
theorem no_dense_of_injective {σ : Type*} {s : ℚ → σ} {a c : ℚ} {b : σ}
    (inj : Function.Injective s) (ac : a < c) : ¬ Signal.DenseAnswer s a c b := by
  intro hit
  obtain ⟨l, al, lc⟩ := exists_between ac
  obtain ⟨x, lx, xc⟩ := exists_between lc
  obtain ⟨u, xu, uc⟩ := exists_between xc
  obtain ⟨d, _, dx, hd⟩ := hit l x al lx xc
  obtain ⟨e, xe, _, he⟩ := hit x u (al.trans lx) xu uc
  exact (dx.trans xe).ne (inj (hd.trans he.symm))

theorem no_interior_of_injective {σ : Type*} {s : ℚ → σ} (inj : Function.Injective s) :
    ¬ Signal.Interior s := by
  rintro ⟨c, pos, _, dense⟩
  obtain ⟨a, ap, ac⟩ := exists_between pos
  obtain ⟨b, hit⟩ := dense a ap ac
  exact no_dense_of_injective inj ac hit

/-- With equality tests at every rational, any possible tape is
isolated by the question where it answers yes. -/
theorem no_centers_equal :
    ¬ Centers (fun i d : ℚ => decide (d = i)) (truthful (fun i d => decide (d = i))) := by
  rintro ⟨c, pos, _, hit⟩
  obtain ⟨a, ap, ac⟩ := exists_between pos
  obtain ⟨_, ⟨x, _, rfl⟩, center⟩ := hit a ap ac
  apply no_dense_of_injective (s := @id ℚ) (b := x) Function.injective_id ac
  intro l u lo lt hi
  obtain ⟨d, dl, du, same⟩ := center {x} l u lo lt hi
  exact ⟨d, dl, du, by simpa [answers] using same x (mem_singleton_self x)⟩

/-- Finitely many equality tests suffice on each truthful input to
recover the price, even though the required number is unbounded. -/
theorem total_vs_truthful :
    Dialogue.Protects bits bitPayoff (fun i d : ℚ => decide (d = i)) id Set.univ ∧
    ¬ Dialogue.Protects bits bitPayoff (fun i d : ℚ => decide (d = i)) id
      (truthful (fun i d => decide (d = i))) :=
  ⟨(bits_iff (Set.subset_univ _) subcover_univ).mpr
    (centers_univ_iff.mpr (room_equal id)), bits_truthful_iff.not.mpr no_centers_equal⟩

/-- The full vector identifies the price. Every procedure that must
finish on each truthful input can nevertheless be protected. -/
theorem truthful_vs_full :
    Dialogue.Protects bits bitPayoff punctured id (truthful punctured) ∧
    ¬ Signal.Protects bits bitPayoff (answers punctured) id :=
  ⟨bits_truthful_iff.mpr punctured_centers,
    Signal.bits_iff.not.mpr (no_interior_of_injective punctured_injective)⟩

end Rati.LogicalInduction.Universal.Effective.Dialogue
