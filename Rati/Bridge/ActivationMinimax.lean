/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ActivationLottery
import Rati.Bridge.ActivationRobust
import Rati.Math.RationalMinimax

/-!
# Exact robustness to the workload mix

For finitely many workloads there is always a rational optimal lottery
of small support with a matching allocation certificate. The number of
support points depends only on the number of cheap signals.

A positive gain on every workload is possible precisely when every
workload mixture admits a profitable deterministic trigger. The trigger
in this last condition is allowed to depend on the mixture.
-/

namespace Rati.Bridge.ActivationRobust

open Finset Rati.Learning ActivationAlternatives ActivationLottery

variable {S B I : Type} [DecidableEq S] [Fintype B] [Fintype I]
    (seen : B → Finset S) (pE pB : I → S → ℚ) (cE cB : I → B → ℚ) (r : I → ℚ)

omit [Fintype I] in
private theorem lottery_eq {A : Type} [Fintype A] (μ : ProbDist A ℚ)
    (E T : A → Finset S) (i : I) :
    lottery seen pE pB cE cB r E T μ.prob i =
      μ.expect (fun a => value seen (pE i) (pB i) (cE i) (cB i) (E a) (T a)) - r i := by
  conv_rhs => rhs; rw [← μ.expect_const (r i)]
  rw [← ProbDist.expect_sub]
  rfl

omit [Fintype B] in
private theorem cost_nonneg {w : I → ℚ} {c : I → B → ℚ}
    (hw : Probability w) (hc : ∀ i b, 0 ≤ c i b) (b : B) :
    0 ≤ mean w c b :=
  sum_nonneg fun i _ => mul_nonneg (hw.1 i) (hc i b)

variable [Nonempty I]

/-- There is a matching pair of lower and upper certificates, even with
the strategy restricted to one threshold and at most `2 |S| + 1` points. -/
theorem certificate_exists [Fintype S] (he : ∀ i b, 0 ≤ cE i b) (hb : ∀ i b, 0 ≤ cB i b) :
    ∃ (d : Threshold) (e b : S → ℚ) (z : ℚ) (w : I → ℚ) (xE xB : B → S → ℚ),
      d.points.card ≤ 2 * Fintype.card S + 1 ∧
      check seen pE pB cE cB r (d.expand e) (d.buy b) d.dist.prob z w xE xB = true := by
  classical
  let A := {a : Finset S × Finset S // Disjoint a.1 a.2}
  let : Nonempty A := ⟨⟨(∅, ∅), by simp⟩⟩
  let E : A → Finset S := fun a => a.val.1
  let T : A → Finset S := fun a => a.val.2
  let u := fun (a : A) => payoff seen pE pB cE cB r (E a) (T a)
  obtain ⟨p, w, z, hp, hw, lo, hi⟩ := Rati.Math.rational_minimax u
  let μ : ProbDist A ℚ := ⟨p, hp.1, hp.2⟩
  obtain ⟨d, size, hd, hE, hT⟩ := rearrange μ E T (fun a => a.property)
  have h (e t : Finset S) (disj : Disjoint e t) :
      value seen (mean w pE) (mean w pB) (mean w cE) (mean w cB) e t ≤ z + average w r := by
    rw [← sub_le_iff_le_add, ← mean_payoff]
    exact hi ⟨(e, t), disj⟩
  obtain ⟨xE, xB, fe, fb, upper⟩ :=
    (upper_iff _ _ _ _ _ (cost_nonneg hw he) (cost_nonneg hw hb) _).mp h
  refine ⟨d, marginal μ E, marginal μ T, z, w, xE, xB, size, decide_eq_true ?_⟩
  refine ⟨⟨⟨d.dist.nonneg, d.dist.sum_eq_one⟩, hd⟩, ?_, hw, fe, fb,
    sub_le_iff_le_add.mpr upper⟩
  intro i
  have low : z ≤ lottery seen pE pB cE cB r E T μ.prob i := lo i
  rw [lottery_eq] at low ⊢
  exact low.trans (sub_le_sub_right (value_le seen hE hT _ _ _ _ (he i) (hb i)) _)

/-- To refute any strictly positive robust return one workload mixture
suffices. For a particular mixture the witness for strict gain may be pure. -/
theorem improves_iff [Finite S] (he : ∀ i b, 0 ≤ cE i b) (hb : ∀ i b, 0 ≤ cB i b) :
    (∃ (A : Type) (_ : Fintype A) (E T : A → Finset S) (π : A → ℚ),
      Strategy E T π ∧ ∀ i, 0 < lottery seen pE pB cE cB r E T π i) ↔
    ∀ w : I → ℚ, Probability w → ∃ e t, Disjoint e t ∧
      0 < average w (payoff seen pE pB cE cB r e t) := by
  constructor
  · rintro ⟨A, _, E, T, π, valid, pos⟩ w hw
    have some_pos : ∃ i, 0 < w i := by
      by_contra! h
      have total := hw.2
      simp [show ∀ i, w i = 0 from fun i => le_antisymm (h i) (hw.1 i)] at total
    obtain ⟨i, hi⟩ := some_pos
    have positive : 0 < average w (lottery seen pE pB cE cB r E T π) :=
      sum_pos' (fun j _ => mul_nonneg (hw.1 j) (pos j).le)
        ⟨i, mem_univ _, mul_pos hi (pos i)⟩
    rw [interchange] at positive
    by_contra! h
    exact positive.not_ge (sum_nonpos fun a _ =>
      mul_nonpos_of_nonneg_of_nonpos (valid.1.1 a) (h (E a) (T a) (valid.2 a)))
  · intro h
    let _ := Fintype.ofFinite S
    obtain ⟨d, e, b, z, w, xE, xB, _, ok⟩ :=
      certificate_exists seen pE pB cE cB r he hb
    obtain ⟨valid, low, hw, fe, fb, upper⟩ := of_decide_eq_true ok
    obtain ⟨u, v, disj, pos⟩ := h w hw
    rw [mean_payoff] at pos
    have lt : 0 < z :=
      (pos.trans_le (sub_le_sub_right (weak_duality seen _ _ _ _ fe fb disj) _)).trans_le upper
    exact ⟨↥d.points, inferInstance, d.expand e, d.buy b, d.dist.prob, valid,
      fun i => lt.trans_le (low i)⟩

end Rati.Bridge.ActivationRobust
