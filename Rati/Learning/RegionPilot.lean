/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RareSupply

/-!
# Selecting a region of a binary family

Choose between a rare-true, rare-false and interior simulation
with an independent pilot. The regions overlap, so mistakes
require a fixed error in estimating the coin probability.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.Rare
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {Θ A : Type*} [Fintype A] {K : Channel Θ A ℝ} {U : Channel Θ Bool ℝ}
    {d ε : ℝ} {m n k : ℕ}

def region (U : Channel Θ Bool ℝ) (d : ℝ) : Option Bool → Θ → Prop
  | none => fun x => ∀ a, d ≤ U x a
  | some a => fun x => U x a ≤ 3 * d

def pick (d p : ℝ) : Option Bool :=
  if p ≤ 2*d then some true else if 1-p ≤ 2*d then some false else none

theorem pick_correct (U : Channel Θ Bool ℝ) (x : Θ) {p : ℝ}
    (h : |U x true - p| ≤ d) : region U d (pick d p) x := by
  have he := abs_le.mp h
  unfold pick
  split
  · change U x true ≤ 3*d
    linarith only [he.2, ‹p ≤ 2*d›]
  split
  · change U x false ≤ 3*d
    rw [complement]
    linarith only [he.1, ‹1-p ≤ 2*d›]
  intro a
  cases a with
  | false => rw [complement]; linarith
  | true => linarith

def onRows {C : Type*} [Fintype C] (K : Channel Θ C ℝ) (s : Θ → Prop) :
    Channel (Subtype s) C ℝ := ⟨fun x => K x.val⟩

theorem choose_pilot (f : A → ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ k : ℕ, ∀ P : ProbDist A ℝ,
      (P.iid k).expect (fun w => |P.expect f - sampleAverage f w|) ≤ ε * d := by
  have ht : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := (ht.const_div_atTop (magnitude f ^ 2)).sqrt
  rw [sqrt_zero] at hu
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (hu.eventually_le_const (mul_pos he hd))).exists
  exact ⟨k, fun P => (average_error P f hk).trans hk'⟩

/-- The first k readings select a processor for the last m. -/
theorem combine (hd : 0 < d) (he : 0 ≤ ε) (f : A → ℝ)
    (hf : ∀ x, (K x).expect f = U x true)
    (hp : ∀ P : ProbDist A ℝ, (P.iid k).expect
      (fun w => |P.expect f - sampleAverage f w|) ≤ ε * d)
    (hh : ∀ a : Option Bool,
      ((onRows K (region U d a)).iid m).Simulates ((onRows U (region U d a)).iid n) ε) :
    (K.iid (k+m)).Simulates (U.iid n) (ε+ε) := by
  choose G hG using hh
  let S (w : Fin k → A) := G (pick d (sampleAverage f w))
  let H : Channel (Fin (k+m) → A) (Word n) ℝ := ⟨fun u =>
    S ((Fin.appendEquiv k m).symm u).1 ((Fin.appendEquiv k m).symm u).2⟩
  refine ⟨H,fun x => tv_test fun z hz => ?_⟩
  let P := K x
  let Q := (U x).iid n
  let F (w : Fin k → A) := ((P.iid m).bind (S w).kernel).expect z
  let D (w : Fin k → A) := |P.expect f - sampleAverage f w| / d
  have hv (w : Fin k → A) : Q.expect z ≤ F w + ε + D w := by
    by_cases hw : |P.expect f - sampleAverage f w| ≤ d
    · rw [show P = K x by rfl, hf] at hw
      have h₁ : tvDist Q ((P.iid m).bind (S w).kernel) ≤ ε :=
        hG _ ⟨x,pick_correct U x hw⟩
      have h₂ := (abs_le.mp ((abs_expect_sub_le_tvDist _ _ z (fun a => (hz a).1)
        (fun a => (hz a).2)).trans h₁)).2
      exact (sub_le_iff_le_add'.mp h₂).trans (le_add_of_nonneg_right
        (div_nonneg (abs_nonneg _) hd.le))
    have h₁ : 1 ≤ D w := (one_le_div hd).mpr (not_le.mp hw).le
    have h₂ : 0 ≤ F w := (test_mem _ hz).1
    exact (test_mem _ hz).2.trans (h₁.trans (le_add_of_nonneg_left (add_nonneg h₂ he)))
  have hb := (P.iid k).expect_mono hv
  rw [expect_const,expect_add,expect_add,expect_const] at hb
  have hl : (P.iid k).expect D ≤ ε := by
    simp only [D,div_eq_mul_inv,expect_mul_const]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hd).mpr (hp P)
  have ht : (H.comp (K.iid (k+m)) x).expect z = (P.iid k).expect F := by
    change ((P.iid (k+m)).bind H.kernel).expect z = _
    rw [expect_bind]
    refine (add_law P (fun u w => (S u w).expect z)).trans ?_
    exact expect_congr _ fun w => (expect_bind _ _ _).symm
  rw [ht]
  change Q.expect z ≤ _
  linarith only [hb,hl]

end Rati.Learning.SampleConversion.Rare
