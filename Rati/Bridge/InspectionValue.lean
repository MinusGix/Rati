/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.LemmaReuse

/-!
# When can an uninformed lottery replace inspection?

Fix a cheap signal. In state `i` buying instead of declining is worth
`g i`. After paying `c i` the decoder buys with probability `q i`. These
are conditional probabilities induced by the test, with its randomness
already averaged out. Without inspection one common probability must
serve all states.

Opposite signs impose lower and upper bounds on that probability. If
two bounds conflict, a prior supported on the offending states makes
the uninformed actions tie while inspection earns a strict gain.
-/

namespace Rati.Bridge.InspectionValue

open Rati.Learning Rati.Math

variable {I : Type} (g c q : I → ℚ)

/-- Net advantage of the test over declining. -/
def gain (i : I) := q i * g i - c i

/-- Always buying with probability `p` does at least as well in every state. -/
def Dominates (p : ℚ) := ∀ i, gain g c q i ≤ p * g i

private theorem positive (i : I) (hi : 0 < g i) (p : ℚ) :
    gain g c q i ≤ p * g i ↔ q i - c i / g i ≤ p := by
  rw [gain, sub_le_comm (a := q i), le_div_iff₀ hi]
  constructor <;> intro h <;> linarith only [h]

private theorem negative (j : I) (hj : g j < 0) (p : ℚ) :
    gain g c q j ≤ p * g j ↔ p ≤ q j + c j / (-g j) := by
  rw [gain, ← sub_le_iff_le_add', le_div_iff₀ (neg_pos.mpr hj)]
  constructor <;> intro h <;> linarith only [h]


/-- One lottery works exactly when every lower bound meets every upper bound.
The extra zero in the maximum handles empty and one-sided state spaces. -/
theorem dominates_iff [Finite I] (hc : ∀ i, 0 ≤ c i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (∃ p, (0 ≤ p ∧ p ≤ 1) ∧ Dominates g c q p) ↔
      ∀ i j, 0 < g i → g j < 0 → q i - q j ≤ c i / g i + c j / (-g j) := by
  constructor
  · rintro ⟨p, _, ok⟩ i j hi hj
    linarith only [(positive g c q i hi p).mp (ok i), (negative g c q j hj p).mp (ok j)]
  · intro pairs
    let _ := Fintype.ofFinite I
    let lower : Option I → ℚ := fun s =>
      s.elim 0 fun i => if 0 < g i then q i - c i / g i else 0
    have upper (a : ℚ) (ha : 0 ≤ a) (h : ∀ i, 0 < g i → q i - c i / g i ≤ a) :
        finMax lower ≤ a := by
      apply finMax_le_iff.mpr
      rintro (_ | i)
      · exact ha
      · change (if 0 < g i then q i - c i / g i else 0) ≤ a
        split
        · exact h i ‹_›
        · exact ha
    refine ⟨finMax lower, ⟨le_finMax lower none, upper 1 zero_le_one fun i hi =>
      (sub_le_self _ (div_nonneg (hc i) hi.le)).trans (hq i).2⟩, fun j => ?_⟩
    rcases lt_trichotomy (g j) 0 with hj | hj | hj
    · apply (negative g c q j hj _).mpr
      refine upper _ (add_nonneg (hq j).1 (div_nonneg (hc j) (neg_pos.mpr hj).le)) ?_
      intro i hi
      linarith only [pairs i j hi hj]
    · simpa [gain, hj] using hc j
    · apply (positive g c q j hj _).mpr
      simpa [lower, hj] using le_finMax lower (some j)

variable [Fintype I]

/-- The same lottery works in expectation for all priors. -/
theorem expect_le {p : ℚ} (h : Dominates g c q p) (μ : ProbDist I ℚ) :
    μ.expect (gain g c q) ≤ p * μ.expect g := by
  rw [← μ.expect_const_mul]
  exact μ.expect_mono h

/-- A violating pair witnesses positive value under a prior on those two
states. Both uninspected plans and all their mixtures earn zero. -/
theorem two_point (i j : I) (hi : 0 < g i) (hj : g j < 0)
    (h : c i / g i + c j / (-g j) < q i - q j) :
    ∃ μ : ProbDist I ℚ, μ.expect g = 0 ∧ 0 < μ.expect (gain g c q) ∧
      ∀ k, k ≠ i → k ≠ j → μ k = 0 := by
  classical
  have hd := sub_pos.mpr (hj.trans hi)
  let t := g i / (g i - g j)
  have ht : 0 < t := div_pos hi hd
  have ht' : t < 1 := (div_lt_one hd).mpr (by linarith only [hj])
  have balance : (1 - t) * g i + t * g j = 0 := by
    have eq : t * (g i - g j) = g i := div_mul_cancel₀ _ hd.ne'
    linarith only [eq]
  refine ⟨ProbDist.mix t ht.le ht'.le (.dirac i) (.dirac j), ?_, ?_, ?_⟩
  · simpa only [ProbDist.expect_mix, ProbDist.expect_dirac] using balance
  · obtain ⟨p, jp, ip⟩ := exists_between
      (show q j + c j / (-g j) < q i - c i / g i by linarith only [h])
    have pi : p * g i < gain g c q i :=
      lt_of_not_ge fun bad => ip.not_ge ((positive g c q i hi p).mp bad)
    have pj : p * g j < gain g c q j :=
      lt_of_not_ge fun bad => jp.not_ge ((negative g c q j hj p).mp bad)
    rw [ProbDist.expect_mix, ProbDist.expect_dirac, ProbDist.expect_dirac]
    linarith only [congrArg (p * ·) balance, mul_lt_mul_of_pos_left pi (sub_pos.mpr ht'),
      mul_lt_mul_of_pos_left pj ht]
  · intro k ki kj
    simp [ki, kj]

/-- A single statewise replacement exists iff inspection never beats the
better of the two uninspected plans under any prior. -/
theorem dominates_iff_priors (hc : ∀ i, 0 ≤ c i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (∃ p, (0 ≤ p ∧ p ≤ 1) ∧ Dominates g c q p) ↔
      ∀ μ : ProbDist I ℚ, μ.expect (gain g c q) ≤ max 0 (μ.expect g) := by
  constructor
  · rintro ⟨p, ⟨hp, hp'⟩, ok⟩ μ
    apply (expect_le g c q ok μ).trans
    rcases le_total (μ.expect g) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hp h).trans (le_max_left _ _)
    · exact (mul_le_of_le_one_left h hp').trans (le_max_right _ _)
  · intro all
    apply (dominates_iff g c q hc hq).mpr
    intro i j hi hj
    by_contra! bad
    obtain ⟨μ, hz, pos, _⟩ := two_point g c q i j hi hj bad
    exact pos.not_ge (by simpa [hz] using all μ)

/-- The greatest possible advantage of inspection over a prior-specific
uninformed choice is at most `δ` iff each opposing pair passes this
denominator-free check. Charging `δ` more turns this into dominance. -/
theorem margin_iff (hc : ∀ i, 0 ≤ c i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {δ : ℚ} (hδ : 0 ≤ δ) :
    (∀ μ : ProbDist I ℚ, μ.expect (gain g c q) ≤ max 0 (μ.expect g) + δ) ↔
      ∀ i j, 0 < g i → g j < 0 →
        g i * (-g j) * (q i - q j) - (-g j) * c i - g i * c j ≤ δ * (g i + (-g j)) := by
  have hc' (i : I) : 0 ≤ c i + δ := add_nonneg (hc i) hδ
  have equiv := (dominates_iff_priors g (fun i => c i + δ) q hc' hq).symm.trans
    (dominates_iff g _ q hc' hq)
  refine Iff.trans ?_ (equiv.trans ?_)
  · refine forall_congr' fun μ => ?_
    have shift : gain g (fun i => c i + δ) q = fun i => gain g c q i - δ := by
      funext i
      simp only [gain, sub_sub]
    rw [shift, μ.expect_sub, μ.expect_const, sub_le_iff_le_add]
  · refine forall_congr' fun i => forall_congr' fun j =>
      imp_congr_right fun hi => imp_congr_right fun hj => ?_
    have hu := neg_pos.mpr hj
    rw [div_add_div _ _ hi.ne' hu.ne', le_div_iff₀ (mul_pos hi hu)]
    constructor <;> intro h <;> linarith only [h]

end Rati.Bridge.InspectionValue
