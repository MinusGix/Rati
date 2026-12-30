/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Bridge.AcquisitionOption
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A first purchase before the horizon is known

The current gross increment and the setup fee are known. The remaining
requests are some prefix of a fixed list. Immediately after the first
choice the entire realized tail is revealed. Even with this information
and the option of buying later, the first choice can have positive
minimax regret. A single lottery over the two extreme lengths witnesses
the bound without seeing the outcome of the buyer's randomization.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionHorizon

open AcquisitionOption

section Continuation

variable (c g : ℚ) (xs : List ℚ)

/-- One known path in the purchase forest. The same fee is available
at every date and only charged on the first paid attempt. -/
def chain : List ℚ → Forest Unit
  | [] => .nil
  | z :: zs => .cons ⟨(), z, c⟩ (chain zs) .nil

def future := (xs.map fun z => max z 0).sum

private theorem future_cons : future (g :: xs) = max g 0 + future xs := by
  simp [future]

theorem future_nonneg : 0 ≤ future xs := by
  induction xs with
  | nil => exact le_rfl
  | cons z zs ih =>
    rw [future_cons]
    exact add_nonneg (le_max_right _ _) ih

theorem future_mono {ys : List ℚ} (h : ys <+: xs) : future ys ≤ future xs := by
  obtain ⟨zs, rfl⟩ := h
  rw [future, future, List.map_append, List.sum_append]
  exact le_add_of_nonneg_right (future_nonneg zs)

/-- The existing backward pass computes the best two tail values.
`Forest.attains` and `Forest.optimal` supply optimality over all plans. -/
theorem tail_values (hc : 0 ≤ c) :
    (chain c xs).value = ⟨future xs, max 0 (future xs - c)⟩ := by
  induction xs with
  | nil =>
    change Values.mk 0 0 = ⟨0, max 0 (0 - c)⟩
    rw [max_eq_left (sub_nonpos.mpr hc)]
  | cons z zs ih =>
    rw [chain, Forest.value_cons, ih, future_cons]
    change Values.mk (future zs + max z 0 + 0)
      (max (max 0 (future zs - c)) (z - c + future zs) + 0) = _
    rw [add_zero, add_zero, add_comm (future zs), max_assoc]
    congr 2
    rcases le_total z 0 with h | h
    · rw [max_eq_right h, zero_add, max_eq_left (by linarith)]
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring

/-- Both first actions retain the optimal continuation in the resulting
ownership state. Direct now still permits buying at a later request. -/
def opening (take : Bool) :=
  (Request.mk () g c).branch (chain c xs).value false take

def advantage := opening c g xs true - opening c g xs false

theorem advantage_eq (hc : 0 ≤ c) :
    advantage c g xs = g - max 0 (c - future xs) := by
  rw [advantage, opening, opening, tail_values c xs hc]
  change g - c + future xs - (0 + max 0 (future xs - c)) = _
  rcases le_total c (future xs) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    ring

theorem immediate (hc : 0 ≤ c) : advantage c g [] = g - c := by
  rw [advantage_eq _ _ _ hc]
  change g - max 0 (c - 0) = _
  rw [sub_zero, max_eq_right hc]

theorem advantage_mono (hc : 0 ≤ c) {ys : List ℚ} (h : ys <+: xs) :
    advantage c g ys ≤ advantage c g xs := by
  rw [advantage_eq _ _ _ hc, advantage_eq _ _ _ hc]
  exact sub_le_sub_left (max_le_max le_rfl (sub_le_sub_left (future_mono xs h) _)) _

/-- Strict reversal excludes indifference at either horizon. -/
theorem switch_iff (hc : 0 ≤ c) :
    advantage c g [] < 0 ∧ 0 < advantage c g xs ↔
      0 < g ∧ g < c ∧ c < g + future xs := by
  rw [immediate _ _ hc, advantage_eq _ _ _ hc, sub_neg, sub_pos, max_lt_iff]
  constructor
  · rintro ⟨h, pos, buy⟩
    exact ⟨pos, h, by linarith⟩
  · rintro ⟨pos, h, buy⟩
    exact ⟨h, pos, by linarith⟩

end Continuation

/-- The buyer pays with probability p. The comparator knows the horizon
before deciding. Both optimize all later actions. -/
def regret (p d : ℚ) := max 0 d - p * d

theorem regret_eq (c g : ℚ) (xs : List ℚ) (p : ℚ) :
    regret p (advantage c g xs) = (chain c (g :: xs)).value.waiting -
      (p * opening c g xs true + (1-p) * opening c g xs false) := by
  have h : (chain c (g :: xs)).value.waiting =
      max (opening c g xs false) (opening c g xs true) := by
    change ((Request.mk () g c).step (chain c xs).value).get false + 0 = _
    rw [add_zero, Request.step_eq]
    rfl
  rw [h, regret, advantage]
  rcases le_total (opening c g xs false) (opening c g xs true) with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    ring

section Interval

variable (a b p : ℚ)

def worst := max (p * max 0 (-a)) ((1-p) * max 0 b)

/-- The numerator is the loss of passing at the high endpoint.
Division by zero gives zero when both endpoint losses vanish. -/
def mix := max 0 b / (max 0 (-a) + max 0 b)

def risk := max 0 (-a) * max 0 b / (max 0 (-a) + max 0 b)

theorem risk_pos_iff : 0 < risk a b ↔ a < 0 ∧ 0 < b := by
  constructor
  · intro pos
    by_cases lo : a < 0
    · by_cases hi : 0 < b
      · exact ⟨lo, hi⟩
      · simp [risk, max_eq_left (not_lt.mp hi)] at pos
    · simp [risk, max_eq_left (neg_nonpos.mpr (not_lt.mp lo))] at pos
  · rintro ⟨lo, hi⟩
    have u := (neg_pos.mpr lo).trans_le (le_max_right 0 (-a))
    have v := hi.trans_le (le_max_right 0 b)
    exact div_pos (mul_pos u v) (add_pos u v)

private theorem costs (hp : 0 ≤ p) (hq : p ≤ 1) (d : ℚ) :
    regret p d = max (p * max 0 (-d)) ((1-p) * max 0 d) := by
  unfold regret
  rcases le_total 0 d with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), mul_zero,
      max_eq_right (mul_nonneg (sub_nonneg.mpr hq) h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), mul_zero,
      max_eq_left (mul_nonneg hp (neg_nonneg.mpr h))]
    ring

theorem interval (hp : 0 ≤ p) (hq : p ≤ 1) {d : ℚ} (lo : a ≤ d) (hi : d ≤ b) :
    regret p d ≤ worst a b p := by
  rw [costs p hp hq, worst]
  exact max_le_max (mul_le_mul_of_nonneg_left (max_le_max le_rfl (neg_le_neg lo)) hp)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl hi) (sub_nonneg.mpr hq))

theorem endpoints (hab : a ≤ b) (hp : 0 ≤ p) (hq : p ≤ 1) :
    max (regret p a) (regret p b) = worst a b p := by
  refine le_antisymm (max_le (interval a b p hp hq le_rfl hab)
    (interval a b p hp hq hab le_rfl)) ?_
  rw [costs p hp hq a, costs p hp hq b]
  exact max_le_max (le_max_left _ _) (le_max_right _ _)

theorem mix_bounds : 0 ≤ mix a b ∧ mix a b ≤ 1 := by
  have h := add_nonneg (le_max_left 0 (-a)) (le_max_left 0 b)
  exact ⟨div_nonneg (le_max_left _ _) h,
    div_le_one_of_le₀ (le_add_of_nonneg_left (le_max_left _ _)) h⟩

private theorem equalize :
    mix a b * max 0 (-a) = risk a b ∧ (1 - mix a b) * max 0 b = risk a b := by
  unfold mix risk
  constructor
  · rw [div_mul_eq_mul_div, mul_comm]
  by_cases h : max 0 (-a) + max 0 b = 0
  · have z : max 0 b = 0 := by linarith [le_max_left 0 (-a), le_max_left 0 b]
    rw [z, mul_zero, mul_zero, zero_div]
  · rw [← div_self h, ← sub_div, add_sub_cancel_right, div_mul_eq_mul_div]

theorem balanced : worst a b (mix a b) = risk a b := by
  rw [worst, (equalize a b).1, (equalize a b).2, max_self]

/-- An adversary can choose the low endpoint with probability mix and
the high endpoint otherwise, independently of the buyer's coin. -/
theorem lottery (hp : 0 ≤ p) (hq : p ≤ 1) :
    risk a b ≤ mix a b * regret p a + (1 - mix a b) * regret p b := by
  obtain ⟨low, high⟩ := equalize a b
  obtain ⟨pos, unit⟩ := mix_bounds a b
  rw [costs p hp hq a, costs p hp hq b]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) pos)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr unit)))
  rw [mul_left_comm, mul_left_comm (1 - mix a b), low, high]
  exact le_of_eq (by ring)

theorem minimax (hab : a ≤ b) (hp : 0 ≤ p) (hq : p ≤ 1) :
    risk a b ≤ worst a b p := by
  obtain ⟨pos, unit⟩ := mix_bounds a b
  have lo := interval a b p hp hq le_rfl hab
  have hi := interval a b p hp hq hab le_rfl
  refine (lottery a b p hp hq).trans ((add_le_add (mul_le_mul_of_nonneg_left lo pos)
    (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr unit))).trans ?_)
  exact le_of_eq (by ring)

end Interval

section Horizons

variable (c g : ℚ) (xs : List ℚ)

/-- Exactly the cases with irreducible regret, even when the buyer may
randomize and has perfect information after acting once. -/
theorem ambiguous_iff (hc : 0 ≤ c) :
    0 < risk (advantage c g []) (advantage c g xs) ↔
      0 < g ∧ g < c ∧ c < g + future xs :=
  (risk_pos_iff _ _).trans (switch_iff c g xs hc)

/-- Every intermediate stopping point is permitted. Only the empty and
full tails are needed to attain the worst expected regret. -/
theorem prefix_worst (hc : 0 ≤ c) (p : ℚ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    IsGreatest {r | ∃ ys, ys <+: xs ∧ regret p (advantage c g ys) = r}
      (worst (advantage c g []) (advantage c g xs) p) := by
  constructor
  · have h := advantage_mono c g xs hc List.nil_prefix
    rw [← endpoints _ _ _ h hp hq]
    rcases max_choice (regret p (advantage c g [])) (regret p (advantage c g xs)) with l | r
    · exact ⟨[], List.nil_prefix, l.symm⟩
    · exact ⟨xs, List.prefix_rfl, r.symm⟩
  · rintro _ ⟨ys, h, rfl⟩
    exact interval _ _ p hp hq (advantage_mono c g ys hc List.nil_prefix)
      (advantage_mono c g xs hc h)

/-- The smallest uniform regret guarantee for a randomized first move.
The probability is chosen before learning which prefix will arrive. -/
theorem prefix_minimax (hc : 0 ≤ c) :
    IsLeast {R | ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ ∀ ys, ys <+: xs → regret p (advantage c g ys) ≤ R}
      (risk (advantage c g []) (advantage c g xs)) := by
  let a := advantage c g []
  let b := advantage c g xs
  constructor
  · obtain ⟨pos, unit⟩ := mix_bounds a b
    refine ⟨mix a b, pos, unit, fun ys h => ?_⟩
    exact ((prefix_worst c g xs hc _ pos unit).2 ⟨ys, h, rfl⟩).trans_eq (balanced a b)
  · rintro _ ⟨p, hp, hq, cap⟩
    obtain ⟨ys, h, eq⟩ := (prefix_worst c g xs hc p hp hq).1
    exact (minimax a b p (advantage_mono c g xs hc List.nil_prefix) hp hq).trans
      (eq ▸ cap ys h)

end Horizons

end Rati.Bridge.AcquisitionHorizon
