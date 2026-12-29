/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateMesh
import Rati.Learning.TwoStateReports

/-!
# Saving an observation with a single choice between two labels

The coin bias may depend on the observation. The adjacent labels
are chosen before rounding. For a reader using the retained
boundary, the two possible errors increase by at most a factor 2r.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Y M : Type*} [Fintype Y] [Fintype M]

/-- Each observation uses a single coin from the indicated set
of biases and a pair of labels, which are allowed to coincide. -/
def Uses [DecidableEq M] (A : Set ℝ) (G : Channel Y M ℝ) : Prop :=
  ∀ y, ∃ (l r : M) (q : ℝ), q ∈ A ∧ ∃ h : q ∈ Icc (0 : ℝ) 1,
    G y = ProbDist.mix q h.1 h.2 (ProbDist.dirac r) (ProbDist.dirac l)

def successor {k : ℕ} (i : Fin (k + 1)) : Fin (k + 1) := ⟨min (i.val + 1) k, by omega⟩

def initial (k i : ℕ) := Finset.univ.filter fun j : Fin (k + 1) => j.val ≤ i

theorem initial_mem {k i : ℕ} (j : Fin (k + 1)) :
    j ∈ initial k i ↔ j.val ≤ i := by simp [initial]

theorem next_mem {k i : ℕ} (hi : i < k) (j : Fin (k + 1)) :
    successor j ∈ initial k i ↔ j.val < i := by
  rw [initial_mem, successor]
  dsimp
  omega

variable (K : Channel Bool Y ℝ)

def regret (t : ℝ) (y : Y) (q : ℝ) := left K t y - line K t y * q

theorem regret_nonneg (t : ℝ) (y : Y) {q : ℝ} (h : q ∈ Icc (0 : ℝ) 1) :
    0 ≤ regret K t y q := by
  apply sub_nonneg.mpr
  rcases le_total 0 (line K t y) with g | g
  · exact (mul_le_of_le_one_right g h.2).trans (le_max_left _ _)
  exact (mul_nonpos_of_nonpos_of_nonneg g h.1).trans (le_max_right _ _)

theorem regret_right {t : ℝ} {y : Y} (h : t ≤ cut K y) : regret K t y 0 = 0 := by
  simp [regret, left_zero K h]

theorem regret_left {t : ℝ} {y : Y} (h : cut K y ≤ t) : regret K t y 1 = 0 := by
  rw [regret, left, line_eq, max_eq_left (mul_nonneg (weight_nonneg K _) (sub_nonneg.mpr h)),
    mul_one, sub_self]

namespace Budget

variable (b : Budget) {k : ℕ} (q : Y → ℝ) (hq : ∀ y, q y ∈ Icc (0 : ℝ) 1)

def encode (k : ℕ) (hq : ∀ y, q y ∈ Icc (0 : ℝ) 1) : Channel Y (Fin (k + 1)) ℝ :=
  ⟨fun y => ProbDist.mix (q y) (hq y).1 (hq y).2
    (ProbDist.dirac (successor (b.slot K k y))) (ProbDist.dirac (b.slot K k y))⟩

theorem encode_uses (k : ℕ) {A : Set ℝ} (h : ∀ y, q y ∈ A) :
    Uses A (b.encode K q k hq) :=
  fun y => ⟨_, _, q y, h y, hq y, rfl⟩

theorem share_eq {i : ℕ} (hi : i < k) (y : Y) :
    share (b.encode K q k hq) (initial k i) y =
      (if (b.slot K k y).val < i then 1 - q y else 0) +
      (if (b.slot K k y).val ≤ i then q y else 0) := by
  simp only [share, encode, ProbDist.mix_apply, ProbDist.dirac_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', next_mem hi, initial_mem]

def target (k : ℕ) (y : Y) := fraction K (b.mark k (b.slot K k y).val) (cut K y)

theorem rounded {p q : ℝ} (t : ℝ) (y : Y)
    (a : q ≤ 2 * b.r * p) (c : 1 - q ≤ 2 * b.r * (1 - p)) :
    regret K t y q ≤ 2 * b.r * regret K t y p := by
  unfold regret left
  rcases le_total 0 (line K t y) with h | h
  · rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left c h]
  rw [max_eq_right h]
  linarith only [mul_le_mul_of_nonpos_left a h]

theorem regret_le {i : ℕ} {t : ℝ} (hi : i < k)
    (h : |position K t - b.mark k i| ≤ b.scale k)
    (a : ∀ y, q y ≤ 2 * b.r * b.target K k y)
    (c : ∀ y, 1 - q y ≤ 2 * b.r * (1 - b.target K k y)) (y : Y) :
    regret K t y (share (b.encode K q k hq) (initial k i) y) ≤
      2 * b.r * regret K t y (fraction K (b.mark k i) (cut K y)) := by
  rw [share_eq K b q hq hi]
  have pos := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) b.pos.le)
    (regret_nonneg K t y (fraction_mem K (b.mark k i) (cut K y)))
  rcases lt_trichotomy (b.slot K k y).val i with e | e | e
  · rw [ite_eq_left e, ite_eq_left e.le, sub_add_cancel, regret_left K (b.slot_before K hi h e)]
    exact pos
  · rw [ite_eq_right (not_lt.mpr e.ge), ite_eq_left e.le, zero_add]
    have w := b.rounded K t y (a y) (c y)
    rwa [target, e] at w
  rw [ite_eq_right e.not_gt, ite_eq_right e.not_ge, add_zero,
    regret_right K (b.slot_after K hi h e)]
  exact pos

end Budget

end Rati.Learning.Channel.TwoState.Storage
