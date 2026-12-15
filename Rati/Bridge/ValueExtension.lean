/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Channel

/-!
# Keeping the ability to respond to a later judgment

Compare one concrete response with every policy using a restricted record.
Lower bounds on the differences suffice. They can be negative when the
response makes mistakes. See `docs/VALUE_EXTENSION.md` for the interpretation.
-/

namespace Rati.Bridge.ValueExtension

open Rati.Math Rati.Learning

variable {X O A R : Type} [Fintype X] [Fintype O] [DecidableEq O] [Fintype A] [Nonempty A]
  [Field R] [LinearOrder R]

/-- Each entry bounds the benefit of the proposed response over action `a`
in case `x`. The comparison uses one evaluator for both policies. -/
def Respects (respond : X → A) (d u : X → A → R) : Prop :=
  ∀ x a, d x a ≤ u x (respond x) - u x a

/-- Smallest expected margin against a policy restricted to `record`. -/
def margin (μ : ProbDist X R) (record : X → O) (d : X → A → R) : R :=
  finMin fun π : O → A => μ.expect fun x => d x (π (record x))

theorem lt_margin_iff (μ : ProbDist X R) (record : X → O) (d : X → A → R) (c : R) :
    c < margin μ record d ↔ ∀ π : O → A, c < μ.expect fun x => d x (π (record x)) := by
  constructor
  · exact fun h π => lt_of_lt_of_le h (finMin_le _ π)
  · intro h
    unfold margin
    obtain ⟨π, hπ⟩ := finMin_exists (fun π : O → A => μ.expect fun x => d x (π (record x)))
    rw [hπ]
    exact h π

section Ordered

variable [IsStrictOrderedRing R]

/-- A fixed response can be worth paying for even when many rankings remain open. -/
theorem beats_of_lt_margin (μ : ProbDist X R) (record : X → O) {respond : X → A}
    {d u : X → A → R} {c : R} (hc : c < margin μ record d) (hu : Respects respond d u)
    (π : O → A) :
    (μ.expect fun x => u x (π (record x))) < (μ.expect fun x => u x (respond x)) - c := by
  rw [lt_sub_comm, ← μ.expect_sub]
  exact lt_of_lt_of_le ((lt_margin_iff μ record d c).mp hc π)
    (μ.expect_mono fun x => hu x (π (record x)))

/-- The implemented successor can disagree with the reference response.
Only its expected shortfall on this decision needs a bound. -/
theorem beats_of_bounded_error (μ : ProbDist X R) (record : X → O) {respond actual : X → A}
    {d u : X → A → R} {c ε : R} (hc : c + ε < margin μ record d) (hu : Respects respond d u)
    (herr : (μ.expect fun x => u x (respond x) - u x (actual x)) ≤ ε) (π : O → A) :
    (μ.expect fun x => u x (π (record x))) < (μ.expect fun x => u x (actual x)) - c := by
  rw [μ.expect_sub, sub_le_comm] at herr
  apply lt_of_lt_of_le (beats_of_lt_margin μ record hc hu π)
  rw [add_comm c, ← sub_sub]
  exact sub_le_sub herr le_rfl

/-- With only these bounds and zero self-comparisons the threshold is sharp.
Additional relations between cases can rule out the witness `u = -d`. -/
theorem robust_iff (μ : ProbDist X R) (record : X → O) (respond : X → A)
    (d : X → A → R) (hself : ∀ x, d x (respond x) = 0) (c : R) :
    (∀ u, Respects respond d u → ∀ π : O → A,
      (μ.expect fun x => u x (π (record x))) < (μ.expect fun x => u x (respond x)) - c) ↔
      c < margin μ record d := by
  refine ⟨fun h => (lt_margin_iff μ record d c).mpr ?_,
    fun hc _ hu => beats_of_lt_margin μ record hc hu⟩
  intro π
  have hπ := h (fun x a => -d x a) (fun x a => by simp [hself]) π
  rw [lt_sub_comm, ← μ.expect_sub] at hπ
  simpa only [hself, neg_zero, zero_sub, neg_neg] using hπ

/-- For nonnegative bounds the margin is positive exactly when some record
has no common zero-loss action on its positive-probability cases. -/
theorem margin_pos_iff (μ : ProbDist X R) (record : X → O)
    (d : X → A → R) (hd : ∀ x a, 0 ≤ d x a) :
    0 < margin μ record d ↔
      ∃ o, ∀ a, ∃ x, record x = o ∧ 0 < μ x ∧ 0 < d x a := by
  rw [lt_margin_iff]
  constructor
  · intro h
    by_contra! hgood
    choose π hπ using hgood
    apply (h π).not_ge
    apply Finset.sum_nonpos
    intro x _
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    · exact mul_nonpos_of_nonneg_of_nonpos (μ.nonneg x) (hπ _ x rfl hx)
  · rintro ⟨o, ho⟩ π
    obtain ⟨x, hx, hm, hp⟩ := ho (π o)
    refine Finset.sum_pos' (fun y _ => mul_nonneg (μ.nonneg y) (hd y _))
      ⟨x, Finset.mem_univ x, ?_⟩
    rw [← hx] at hp
    exact mul_pos hm hp

/-- A comparison with one fallback needs only bounds on the consequences
of review. The three cases can aggregate many different discoveries.
`none` allows keeping the fallback, and `some false` charges for errors. -/
theorem review_beats_fallback (μ : ProbDist X R) (outcome : X → Option Bool)
    (review fallback : X → R) (g b c : R)
    (gain : ∀ x, outcome x = some true → g ≤ review x - fallback x)
    (loss : ∀ x, outcome x = some false → -b ≤ review x - fallback x)
    (keep : ∀ x, outcome x = none → fallback x ≤ review x)
    (price : c < (μ.expect fun x => if outcome x = some true then 1 else 0) * g -
      (μ.expect fun x => if outcome x = some false then 1 else 0) * b) :
    μ.expect fallback < μ.expect review - c := by
  rw [lt_sub_comm, ← μ.expect_sub]
  rw [← μ.expect_mul_const, ← μ.expect_mul_const, ← μ.expect_sub] at price
  refine lt_of_lt_of_le price (μ.expect_mono fun x => ?_)
  rcases hx : outcome x with _ | (_ | _)
  · simpa [hx] using sub_nonneg.mpr (keep x hx)
  · simpa [hx] using loss x hx
  · simpa [hx] using gain x hx

end Ordered

/-- With no record each competing policy chooses one action in all cases. -/
theorem blind_margin (μ : ProbDist X R) (d : X → A → R) :
    margin μ (fun _ => ()) d = finMin fun a => μ.expect fun x => d x a :=
  finMin_comp_surj (fun a => μ.expect fun x => d x a)
    (g := fun π : Unit → A => π ()) (fun a => ⟨fun _ => a, rfl⟩)

/-- In the two-case model, protection avoids loss `b` in the first case
and release avoids loss `g` in the second. -/
def binaryLoss (b g : R) (needsProtection protect : Bool) : R :=
  if needsProtection then (if protect then 0 else b) else (if protect then g else 0)

theorem binary_margin (μ : ProbDist Bool R) (b g : R) :
    margin μ (fun _ => ()) (binaryLoss b g) = min (μ true * b) (μ false * g) := by
  rw [blind_margin, finMin_bool, min_comm]
  simp [ProbDist.expect, binaryLoss]

/-- A compromise (`none`) and two specific actions. The losses of the
compromise may depend on the same unresolved judgment. -/
def compromiseLoss (s t : ℚ) (x : Bool) : Option Bool → ℚ
  | none => if x then s else t
  | some a => binaryLoss 2 2 x a

theorem compromise_margin (s t : ℚ) :
    margin ProbDist.uniform (fun _ => ()) (compromiseLoss s t) = min 1 ((s + t) / 2) := by
  rw [blind_margin]
  have h (a : Option Bool) :
      (ProbDist.uniform.expect fun x => compromiseLoss s t x a) =
        if a = none then (s + t) / 2 else 1 := by
    rcases a with _ | (_ | _) <;>
      norm_num [ProbDist.expect, compromiseLoss, binaryLoss]
    ring
  simp_rw [h]
  apply le_antisymm
  · exact le_min (finMin_le _ (some true)) (finMin_le _ none)
  · refine le_finMin_iff.mpr fun a => ?_
    split
    · exact min_le_right _ _
    · exact min_le_left _ _

/-- Each entry separately can be zero for `s ∈ [0,2]`. Simultaneous zero
loss for the compromise is impossible under the shared constraint. -/
theorem shared_compromise (s : ℚ) :
    margin ProbDist.uniform (fun _ => ()) (compromiseLoss s (2 - s)) = 1 ∧
    margin ProbDist.uniform (fun _ => ()) (compromiseLoss 0 0) = 0 := by
  rw [compromise_margin, compromise_margin, show (s + (2 - s)) / 2 = 1 by ring]
  norm_num

end Rati.Bridge.ValueExtension
