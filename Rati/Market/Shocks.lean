/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Veto
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Why One Was Shocked

Something happens that one thought very unlikely. Was it bad luck, was one of one's beliefs false,
or is the truth something that one has never thought of? Here one has a list of ideas with shares,
each idea gives chances to events, and prices are the averages.

* **`surprise_split`**: the surprise is exactly how far the event changes one's mind, plus how
  surprising it still is in hindsight.
* **`finer_explains_more`**: how much is which depends on how finely the ideas are told apart. If
  each of them settles the question, as with proofs, nothing is left over (`residue_eq_zero`). If
  all are equally surprised, one learns nothing (`revision_eq_zero_iff`).
* **`price_le_of_insight`**: an idea can jump from a tiny share to a large one only by a shock.
  Otherwise it has to climb through many smaller surprises.
* **`three_causes`**: what is left over in hindsight is bad luck, which the true chances share, plus
  what all ideas on the list miss.
* **`avoidable_le`**, **`unlisted_truth`**: bad luck aside, the surprises of a whole life add up to
  at most the description length of the truth if it is on the list. If everything on the list always
  differs from it by a margin, they grow in proportion to time.

The true chances are not known, so the last results do not say which case one is in. Two tests do
not need them.

* **`conversions_refute`**: if the truth is on the list, changing one's mind back and forth `n`
  times has a chance that falls exponentially with `n`. So whoever keeps being converted should
  doubt the list, and not only the last idea.
* **`luck_has_no_author`**: bad luck is what nobody could have foretold. If an idea that was written
  down beforehand, or is charged for its description, explains the past much better than one's
  prices did, it was hardly luck.

## What is not covered

The lists are finite and the ideas give complete chances for the next outcome. A truth may be
missing from the list without ever failing the tests. `MissingIdea` shows when this happens, and
what a failed test says about the idea that is missing.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. What a shock is made of -/

section Split

variable {I : Type*} [Fintype I]

/-- The price of an event if idea `i` has the share `s i` and gives the event the chance `q i`. -/
def priceOf (s q : I → ℝ) : ℝ := ∑ i, s i * q i

/-- The share of idea `i` after the event, by Bayes' rule. -/
noncomputable def after (s q : I → ℝ) (i : I) : ℝ := s i * q i / priceOf s q

/-- How far the event changed one's mind: the relative entropy of the new shares. -/
noncomputable def revision (s q : I → ℝ) : ℝ := ∑ i, after s q i * Real.log (after s q i / s i)

/-- How surprising the event still is, on average, for the ideas that one holds after it. -/
noncomputable def residue (s q : I → ℝ) : ℝ := ∑ i, after s q i * Real.log (1 / q i)

/-- The shares are positive and add up to `1`, the chances are chances, and the event was possible
according to at least one idea. -/
structure Ideas (s q : I → ℝ) : Prop where
  pos : ∀ i, 0 < s i
  sum_one : ∑ i, s i = 1
  nonneg : ∀ i, 0 ≤ q i
  le_one : ∀ i, q i ≤ 1
  possible : ∃ i, q i ≠ 0

variable {s q : I → ℝ}

theorem Ideas.price_pos (h : Ideas s q) : 0 < priceOf s q := by
  obtain ⟨i, hi⟩ := h.possible
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h.pos j).le (h.nonneg j))
    ⟨i, Finset.mem_univ i, mul_pos (h.pos i) ((h.nonneg i).lt_of_ne' hi)⟩

theorem Ideas.after_nonneg (h : Ideas s q) (i : I) : 0 ≤ after s q i :=
  div_nonneg (mul_nonneg (h.pos i).le (h.nonneg i)) h.price_pos.le

theorem Ideas.after_sum (h : Ideas s q) : ∑ i, after s q i = 1 := by
  simp only [after]
  rw [← Finset.sum_div]
  exact div_self h.price_pos.ne'

theorem Ideas.after_div (h : Ideas s q) (i : I) : after s q i / s i = q i / priceOf s q := by
  have := (h.pos i).ne'
  rw [after]
  field_simp

/-- **A Shock Has Two Parts**: the surprise at an event is how far it changed one's mind, plus how
surprising it remains in hindsight. -/
theorem surprise_split (h : Ideas s q) :
    Real.log (1 / priceOf s q) = revision s q + residue s q := by
  have h1 : Real.log (1 / priceOf s q) = ∑ i, after s q i * Real.log (1 / priceOf s q) := by
    rw [← Finset.sum_mul, h.after_sum, one_mul]
  rw [h1, revision, residue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hq : q i = 0
  · simp [after, hq]
  · rw [h.after_div, ← mul_add, ← Real.log_mul (div_ne_zero hq h.price_pos.ne')
      (one_div_ne_zero hq)]
    congr 2
    have := h.price_pos.ne'
    field_simp

/-- The term of idea `i` in the revision, compared with the change of its share. -/
private theorem revision_term (h : Ideas s q) (i : I) :
    after s q i - s i ≤ after s q i * Real.log (after s q i / s i) ∧
      (after s q i - s i = after s q i * Real.log (after s q i / s i) → after s q i = s i) := by
  have hs := h.pos i
  rcases (h.after_nonneg i).eq_or_lt with h0 | h0
  · rw [← h0]
    exact ⟨by linarith, fun h1 => by linarith⟩
  · have h1 : after s q i * (s i / after s q i - 1) = s i - after s q i := by field_simp
    have h2 : Real.log (after s q i / s i) = -Real.log (s i / after s q i) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : 0 < s i / after s q i := div_pos hs h0
    constructor
    · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h3) h0.le
      linarith
    · intro h4
      by_contra h5
      have h6 : s i / after s q i ≠ 1 := fun h7 => h5 ((div_eq_one_iff_eq h0.ne').mp h7).symm
      have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos h3 h6) h0
      linarith

theorem revision_nonneg (h : Ideas s q) : 0 ≤ revision s q := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (revision_term h i).1
  rwa [Finset.sum_sub_distrib, h.after_sum, h.sum_one, sub_self] at h1

theorem residue_nonneg (h : Ideas s q) : 0 ≤ residue s q :=
  Finset.sum_nonneg fun i _ => by
    rcases (h.nonneg i).eq_or_lt with h0 | h0
    · simp [after, ← h0]
    · exact mul_nonneg (h.after_nonneg i) (Real.log_nonneg ((one_le_div h0).mpr (h.le_one i)))

/-- One learns nothing from a shock if and only if it shocks all ideas alike. -/
theorem revision_eq_zero_iff (h : Ideas s q) : revision s q = 0 ↔ ∀ i, q i = priceOf s q := by
  have hp := h.price_pos.ne'
  have h1 : ∀ i, after s q i = s i ↔ q i = priceOf s q := fun i => by
    rw [← div_eq_one_iff_eq (h.pos i).ne', h.after_div, div_eq_one_iff_eq hp]
  constructor
  · intro h0 i
    have h2 : ∑ i, (after s q i * Real.log (after s q i / s i) - (after s q i - s i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h.after_sum, h.sum_one, sub_self,
        sub_zero]
      exact h0
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      sub_nonneg.mpr (revision_term h i).1).mp h2 i (Finset.mem_univ i)
    exact (h1 i).mp ((revision_term h i).2 (sub_eq_zero.mp h3).symm)
  · intro h0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(h1 i).mpr (h0 i), div_self (h.pos i).ne', Real.log_one, mul_zero]

/-- **Proofs Leave No Residue**: if every idea settles the question, the whole shock is a change of
mind. -/
theorem residue_eq_zero (h : ∀ i, q i = 0 ∨ q i = 1) : residue s q = 0 :=
  Finset.sum_eq_zero fun i _ => by rcases h i with h | h <;> simp [after, h]

/-- **No Sudden Insight without a Shock**: an event can raise an idea from the share `s i` to the
share `after s q i` only if its price is at most the quotient of the two. -/
theorem price_le_of_insight (h : Ideas s q) (i : I) : priceOf s q * after s q i ≤ s i := by
  rw [after, mul_div_cancel₀ _ h.price_pos.ne']
  exact mul_le_of_le_one_right (h.pos i).le (h.le_one i)

/-- **Changes of Mind Are Bounded**: whatever happens, in however many steps, one's mind changes at
most by the description length `log (1 / s i)` of the ideas one ends up with. -/
theorem revision_le (h : Ideas s q) :
    revision s q ≤ ∑ i, after s q i * Real.log (1 / s i) := by
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (h.after_nonneg i).eq_or_lt with h0 | h0
  · simp [← h0]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos h0 (h.pos i)) ?_) h0.le
    refine div_le_div_of_nonneg_right ?_ (h.pos i).le
    exact h.after_sum ▸ Finset.single_le_sum (fun j _ => h.after_nonneg j) (Finset.mem_univ i)

/-! ### The level of description -/

private theorem residue_eq (s q : I → ℝ) :
    residue s q = (∑ i, s i * -(q i * Real.log (q i))) / priceOf s q := by
  rw [residue, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [after, one_div, Real.log_inv]
  ring

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The share of a whole group of ideas. -/
def groupShare (f : I → J) (s : I → ℝ) (j : J) : ℝ := ∑ i with f i = j, s i

/-- The chance that a whole group of ideas gives to the event. -/
noncomputable def groupChance (f : I → J) (s q : I → ℝ) (j : J) : ℝ :=
  (∑ i with f i = j, s i * q i) / groupShare f s j

omit [Fintype J] in
private theorem groupShare_pos (h : Ideas s q) {f : I → J} (hf : Function.Surjective f) (j : J) :
    0 < groupShare f s j := by
  obtain ⟨i, hi⟩ := hf j
  exact Finset.sum_pos (fun i _ => h.pos i) ⟨i, by simp [hi]⟩

theorem priceOf_group (h : Ideas s q) {f : I → J} (hf : Function.Surjective f) :
    priceOf (groupShare f s) (groupChance f s q) = priceOf s q := by
  have h1 : ∀ j, groupShare f s j * groupChance f s q j = ∑ i with f i = j, s i * q i := fun j =>
    mul_div_cancel₀ _ (groupShare_pos h hf j).ne'
  simp only [priceOf, h1]
  exact Finset.sum_fiberwise _ f _

theorem Ideas.group (h : Ideas s q) {f : I → J} (hf : Function.Surjective f) :
    Ideas (groupShare f s) (groupChance f s q) where
  pos := groupShare_pos h hf
  sum_one := by rw [← h.sum_one]; exact Finset.sum_fiberwise _ f _
  nonneg j := div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (h.pos i).le (h.nonneg i))
    (groupShare_pos h hf j).le
  le_one j := (div_le_one (groupShare_pos h hf j)).mpr (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (h.pos i).le (h.le_one i))
  possible := by
    by_contra h0
    push Not at h0
    have h1 := h.price_pos
    rw [← priceOf_group h hf, priceOf, Finset.sum_eq_zero fun j _ => by rw [h0 j, mul_zero]] at h1
    exact lt_irrefl 0 h1

/-- **Finer Ideas Explain More**: if ideas are split into finer ones, the event is exactly as
surprising as before, but more of the surprise becomes a change of mind and less is left over. -/
theorem finer_explains_more (h : Ideas s q) {f : I → J} (hf : Function.Surjective f) :
    revision (groupShare f s) (groupChance f s q) ≤ revision s q ∧
      residue s q ≤ residue (groupShare f s) (groupChance f s q) := by
  have hres : residue s q ≤ residue (groupShare f s) (groupChance f s q) := by
    rw [residue_eq, residue_eq, priceOf_group h hf]
    refine div_le_div_of_nonneg_right ?_ h.price_pos.le
    rw [← Finset.sum_fiberwise _ f]
    refine Finset.sum_le_sum fun j _ => ?_
    have hS := groupShare_pos h hf j
    have h2 := Real.convexOn_mul_log.map_sum_le (t := Finset.univ.filter fun i => f i = j)
      (w := fun i => s i / groupShare f s j) (p := q) (fun i _ => (div_pos (h.pos i) hS).le)
      (by rw [← Finset.sum_div]; exact div_self hS.ne') fun i _ => h.nonneg i
    have h3 : ∑ i with f i = j, (s i / groupShare f s j) • q i = groupChance f s q j := by
      rw [groupChance, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul]
      ring
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 hS.le
    rw [Finset.mul_sum] at h4
    have h5 : ∀ i, groupShare f s j * ((s i / groupShare f s j) • (q i * Real.log (q i))) =
        s i * (q i * Real.log (q i)) := fun i => by
      rw [smul_eq_mul]
      field_simp
    simp only [h5] at h4
    simp only [mul_neg, Finset.sum_neg_distrib]
    exact neg_le_neg h4
  have h6 := surprise_split h
  have h7 := surprise_split (h.group hf)
  rw [priceOf_group h hf] at h7
  exact ⟨by linarith, hres⟩

end Split

/-! ## §2. Going back and forth -/

section Flips

variable {O : Type*} [Fintype O]

/-- One watches a price and counts how often it has risen from `a` or less to `b` or more. The first
entry is the count so far; the second says whether one is waiting for the next rise to be completed.
This is the step when the price becomes `m`. -/
noncomputable def watch (a b : ℝ) (s : ℕ × Bool) (m : ℝ) : ℕ × Bool :=
  if s.2 then (if b ≤ m then (s.1 + 1, false) else s) else (if m ≤ a then (s.1, true) else s)

/-- The count, and whether one is waiting, after a run of outcomes, for the price `M`. -/
noncomputable def rises (a b : ℝ) (M : (t : ℕ) → (Fin t → O) → ℝ) :
    (t : ℕ) → (Fin t → O) → ℕ × Bool
  | 0, h => watch a b (0, false) (M 0 h)
  | t + 1, h => watch a b (rises a b M t (Fin.init h)) (M (t + 1) h)

/-- The wealth of the trader who buys when the price is at most `a` and sells when it is at least
`b`, each time with everything that they have. -/
noncomputable def flipWealth (a b : ℝ) (s : ℕ × Bool) (m : ℝ) : ℝ :=
  (b / a) ^ s.1 * if s.2 then m / a else 1

theorem flipWealth_watch_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (s : ℕ × Bool) {m : ℝ} :
    flipWealth a b (watch a b s m) m ≤ flipWealth a b s m := by
  have hpow : ∀ n : ℕ, 0 ≤ (b / a) ^ n := fun n => pow_nonneg (div_pos (ha.trans hab) ha).le n
  obtain ⟨n, c⟩ := s
  cases c
  · simp only [watch, Bool.false_eq_true, ite_false]
    split_ifs with h
    · simp only [flipWealth, ite_true, Bool.false_eq_true, ite_false]
      exact mul_le_mul_of_nonneg_left ((div_le_one ha).mpr h) (hpow n)
    · exact le_rfl
  · simp only [watch, ite_true]
    split_ifs with h
    · simp only [flipWealth, ite_true, Bool.false_eq_true, ite_false, mul_one, pow_succ]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h ha.le) (hpow n)
    · exact le_rfl

/-- `M` is a fair price at the chances `r`: on average it does not change. -/
def FairPrice (r : Chances O) (M : (t : ℕ) → (Fin t → O) → ℝ) : Prop :=
  ∀ t h, ∑ o, r t h o * M (t + 1) (Fin.snoc h o) = M t h

private theorem flipWealth_evidence {r : Chances O} (hr : Proper r) {M : (t : ℕ) → (Fin t → O) → ℝ}
    {g : ℝ} (hg : 1 ≤ g) (hM : ∀ t h, ∑ o, r t h o * M (t + 1) (Fin.snoc h o) ≤ g * M t h)
    (h0 : ∀ t h, 0 ≤ M t h) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Evidence r fun t h => flipWealth a b (rises a b M t h) (M t h) / g ^ t where
  start h := by
    rw [pow_zero, div_one]
    exact (flipWealth_watch_le ha hab _).trans (by simp [flipWealth])
  nonneg t h := by
    refine div_nonneg (mul_nonneg (pow_nonneg (div_pos (ha.trans hab) ha).le _) ?_) (by positivity)
    split_ifs
    · exact div_nonneg (h0 t h) ha.le
    · exact zero_le_one
  fair t h := by
    have hg0 : 0 < g := one_pos.trans_le hg
    have h1 : ∀ o, rises a b M (t + 1) (Fin.snoc h o) =
        watch a b (rises a b M t h) (M (t + 1) (Fin.snoc h o)) := fun o => by
      rw [rises, Fin.init_snoc]
    simp only [h1, ← mul_div_assoc, ← Finset.sum_div]
    rw [pow_succ', ← div_div, div_le_div_iff_of_pos_right (pow_pos hg0 t), div_le_iff₀' hg0]
    refine (Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (flipWealth_watch_le ha hab _)
      (hr.pos t h o).le).trans ?_
    obtain ⟨n, c⟩ := rises a b M t h
    have hn : 0 ≤ (b / a) ^ n := pow_nonneg (div_pos (ha.trans hab) ha).le n
    cases c
    · simp only [flipWealth, Bool.false_eq_true, ite_false, mul_one]
      rw [← Finset.sum_mul, hr.sum_one, one_mul]
      exact le_mul_of_one_le_left hn hg
    · simp only [flipWealth, ite_true]
      calc _ = (b / a) ^ n * ((∑ o, r t h o * M (t + 1) (Fin.snoc h o)) / a) := by
            rw [Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun o _ => by ring
        _ ≤ (b / a) ^ n * (g * M t h / a) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hM t h) ha.le) hn
        _ = _ := by ring

omit [Fintype O] in
private theorem refuted_of_rises {M : (t : ℕ) → (Fin t → O) → ℝ} {a b : ℝ} {n : ℕ} (hn : 0 < n)
    (t : ℕ) (h : Fin t → O) (hc : n ≤ (rises a b M t h).1) :
    ∃ (s : ℕ) (hs : s ≤ t), (b / a) ^ n ≤
      flipWealth a b (rises a b M s (upTo hs h)) (M s (upTo hs h)) := by
  have hstep : ∀ (s : ℕ × Bool) (m : ℝ), s.1 < n → n ≤ (watch a b s m).1 →
      watch a b s m = (n, false) := by
    rintro ⟨k, c⟩ m hk hc
    simp only [watch] at hc ⊢
    split_ifs at hc ⊢ with h1 h2 h2
    · exact Prod.ext (by simp only at hc hk ⊢; omega) rfl
    · simp only at hc hk; omega
    · simp only at hc hk; omega
    · simp only at hc hk; omega
  induction t with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    have h1 := hstep (0, false) (M 0 h) hn hc
    change _ ≤ flipWealth a b (watch a b (0, false) (M 0 h)) (M 0 h)
    rw [h1]
    simp [flipWealth]
  | succ t ih =>
    by_cases h1 : n ≤ (rises a b M t (Fin.init h)).1
    · obtain ⟨s, hs, h2⟩ := ih (Fin.init h) h1
      exact ⟨s, hs.trans t.le_succ, h2⟩
    · refine ⟨t + 1, le_rfl, ?_⟩
      have h2 := hstep _ _ (not_le.mp h1) hc
      change _ ≤ flipWealth a b (watch a b (rises a b M t (Fin.init h)) (M (t + 1) h)) (M (t + 1) h)
      rw [h2]
      simp [flipWealth]

open Classical in
/-- The same for a price that may grow on average, by at most the factor `g` per round. Then the
chance that it rises `n` times within `T` rounds is at most `g ^ T * (a / b) ^ n`. -/
theorem rises_le_of_growth {r : Chances O} (hr : Proper r) {M : (t : ℕ) → (Fin t → O) → ℝ} {g : ℝ}
    (hg : 1 ≤ g) (hM : ∀ t h, ∑ o, r t h o * M (t + 1) (Fin.snoc h o) ≤ g * M t h)
    (h0 : ∀ t h, 0 ≤ M t h) {a b : ℝ} (ha : 0 < a) (hab : a < b) (n T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => n ≤ (rises a b M T h).1),
      probability r T h ≤ g ^ T * (a / b) ^ n := by
  have hb := ha.trans hab
  have hg0 : 0 < g := one_pos.trans_le hg
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.zero_le, Finset.filter_true, pow_zero, mul_one]
    exact (sum_probability hr T).le.trans (one_le_pow₀ hg)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hr T h).le)
    (truth_survives hr (flipWealth_evidence hr hg hM h0 ha hab)
      (mul_pos (pow_pos hg0 T) (pow_pos (div_pos ha hb) n)) T)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
  obtain ⟨s, hs, h1⟩ := refuted_of_rises hn T h (Finset.mem_filter.mp hh).2
  refine ⟨s, hs, ?_⟩
  rw [one_div, mul_inv, ← inv_pow (a / b), inv_div, ← div_eq_inv_mul]
  exact div_le_div₀ ((pow_nonneg (div_pos hb ha).le n).trans h1) h1 (pow_pos hg0 s)
    (pow_le_pow_right₀ hg hs)

open Classical in
/-- **No One Expects to Go Back and Forth**: if a price is fair, the chance that it ever rises `n`
times from `a` or less to `b` or more is at most `(a / b) ^ n`. This is Dubins' inequality. -/
theorem rises_le {r : Chances O} (hr : Proper r) {M : (t : ℕ) → (Fin t → O) → ℝ}
    (hM : FairPrice r M) (h0 : ∀ t h, 0 ≤ M t h) {a b : ℝ} (ha : 0 < a) (hab : a < b) (n T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => n ≤ (rises a b M T h).1),
      probability r T h ≤ (a / b) ^ n := by
  simpa using rises_le_of_growth hr le_rfl (fun t h => by rw [one_mul, hM t h]) h0 ha hab n T

variable {Θ : Type*} [Fintype Θ]

/-- The chances quoted by a Bayesian who starts with the share `share θ` for idea `θ`. -/
noncomputable def quoted (r : Θ → Chances O) (share : Θ → ℝ) : Chances O :=
  fun t h o => ∑ θ, posterior r share t h θ * r θ t h o

variable {r : Θ → Chances O} {share : Θ → ℝ}

theorem ideas_run (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ = 1)
    (t : ℕ) (h : Fin t → O) : Ideas share fun θ => probability (r θ) t h where
  pos := hs
  sum_one := hs1
  nonneg θ := (probability_pos (hr θ) t h).le
  le_one θ := sum_probability (hr θ) t ▸ Finset.single_le_sum
    (fun k _ => (probability_pos (hr θ) t k).le) (Finset.mem_univ h)
  possible := by
    by_contra h0
    push Not at h0
    have : IsEmpty Θ := ⟨fun θ => (probability_pos (hr θ) t h).ne' (h0 θ)⟩
    simp at hs1

private theorem quoted_eq (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (t : ℕ) (h : Fin t → O) (o : O) :
    priceOf share (fun θ => probability (r θ) t h) * quoted r share t h o =
      priceOf share fun θ => probability (r θ) (t + 1) (Fin.snoc h o) := by
  have h1 := (ideas_run hr hs hs1 t h).price_pos.ne'
  rw [quoted, Finset.mul_sum, priceOf]
  refine Finset.sum_congr rfl fun θ _ => ?_
  change _ * (share θ * probability (r θ) t h / priceOf share _ * _) = _
  simp only [probability_snoc]
  field_simp
  rw [priceOf]
  ring

theorem quoted_proper (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) : Proper (quoted r share) where
  pos t h o := pos_of_mul_pos_right (quoted_eq hr hs hs1 t h o ▸
    (ideas_run hr hs hs1 (t + 1) (Fin.snoc h o)).price_pos)
    (ideas_run hr hs hs1 t h).price_pos.le
  sum_one t h := by
    simp only [quoted]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hr _).sum_one, mul_one]
    exact (ideas_run hr hs hs1 t h).after_sum

/-- The price of a run is the average of the chances that the ideas give to it. -/
theorem probability_quoted (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (t : ℕ) (h : Fin t → O) :
    probability (quoted r share) t h = priceOf share fun θ => probability (r θ) t h := by
  induction t with
  | zero => simp [probability, priceOf, hs1]
  | succ t ih =>
    rw [← Fin.snoc_init_self h, probability_snoc, ih, quoted_eq hr hs hs1]

/-- The share of an idea is a fair price. -/
theorem posterior_fair (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (θ : Θ) :
    FairPrice (quoted r share) fun t h => posterior r share t h θ := fun t h => by
  have h1 : ∀ o, quoted r share t h o * posterior r share (t + 1) (Fin.snoc h o) θ =
      posterior r share t h θ * r θ t h o := fun o => by
    have h2 := (ideas_run hr hs hs1 t h).price_pos.ne'
    have h3 := (ideas_run hr hs hs1 (t + 1) (Fin.snoc h o)).price_pos.ne'
    change _ * (share θ * probability (r θ) (t + 1) (Fin.snoc h o) / priceOf share _) =
      share θ * probability (r θ) t h / priceOf share _ * _
    rw [mul_div_assoc', div_eq_iff h3, ← quoted_eq hr hs hs1, probability_snoc]
    field_simp
  simp only [h1, ← Finset.mul_sum, (hr θ).sum_one, mul_one]

open Classical in
/-- **Whoever Keeps Being Converted Has the Wrong List**: if some listed idea `θ` is true, the
chance that a fair price, for instance the share of any idea, rises `n` times from `a` or less to
`b` or more is at most `(a / b) ^ n / share θ`. So going back and forth refutes all ideas at once.
-/
theorem conversions_refute (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) {M : (t : ℕ) → (Fin t → O) → ℝ} (hM : FairPrice (quoted r share) M)
    (h0 : ∀ t h, 0 ≤ M t h) {a b : ℝ} (ha : 0 < a) (hab : a < b) (θ : Θ) (n T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => n ≤ (rises a b M T h).1),
      probability (r θ) T h ≤ (a / b) ^ n / share θ := by
  rw [le_div_iff₀ (hs θ), Finset.sum_mul]
  refine (Finset.sum_le_sum fun h _ => ?_).trans
    (rises_le (quoted_proper hr hs hs1) hM h0 ha hab n T)
  rw [probability_quoted hr hs hs1, mul_comm]
  exact Finset.single_le_sum (f := fun θ => share θ * probability (r θ) T h)
    (fun j _ => mul_nonneg (hs j).le (probability_pos (hr j) T h).le) (Finset.mem_univ θ)

end Flips

/-! ## §3. Bad luck, a false belief, or a missing idea -/

section Causes

variable {I : Type*} [Fintype I] {s q : I → ℝ}

/-- How much worse the ideas that one ends up with explain the event than its true chance `c`. It is
negative if they happen to explain it better. -/
noncomputable def missing (s q : I → ℝ) (c : ℝ) : ℝ := ∑ i, after s q i * Real.log (c / q i)

/-- **Three Causes of a Shock**: the surprise at an event of true chance `c` is the surprise that
nobody could have avoided, plus how far one changed one's mind, plus what all one's ideas miss. -/
theorem three_causes (h : Ideas s q) {c : ℝ} (hc : 0 < c) :
    Real.log (1 / priceOf s q) = Real.log (1 / c) + revision s q + missing s q c := by
  have h1 : residue s q = Real.log (1 / c) + missing s q c := by
    have h2 : Real.log (1 / c) = ∑ i, after s q i * Real.log (1 / c) := by
      rw [← Finset.sum_mul, h.after_sum, one_mul]
    rw [h2, residue, missing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hq : q i = 0
    · simp [after, hq]
    · rw [← mul_add, ← Real.log_mul (one_div_ne_zero hc.ne') (div_ne_zero hc.ne' hq)]
      congr 2
      field_simp
  rw [surprise_split h, h1]
  ring

/-- **A Listed Truth Can Only Be Missed Once**: if the truth is on the list, then over any length of
time the avoidable surprise adds up to at most the description length of the truth. -/
theorem avoidable_le (h : Ideas s q) {i : I} (hi : 0 < q i) :
    revision s q + missing s q (q i) ≤ Real.log (1 / s i) := by
  have h1 := three_causes h hi
  have h2 : s i * q i ≤ priceOf s q := Finset.single_le_sum (f := fun j => s j * q j)
    (fun j _ => mul_nonneg (h.pos j).le (h.nonneg j)) (Finset.mem_univ i)
  have h3 := Real.log_le_log (one_div_pos.mpr h.price_pos)
    (one_div_le_one_div_of_le (mul_pos (h.pos i) hi) h2)
  rw [← one_div_mul_one_div, Real.log_mul (one_div_ne_zero (h.pos i).ne')
    (one_div_ne_zero hi.ne')] at h3
  linarith

variable {O Θ : Type*} [Fintype O] [Fintype Θ]

/-- What a list of ideas, each with its share, would have earned by betting against `r`. -/
private theorem list_evidence {r : Chances O} (hr : Proper r) {e : Θ → Chances O}
    (he : ∀ θ, Proper (e θ)) {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ ≤ 1) :
    Evidence r fun t h => (∑ θ, share θ * probability (e θ) t h) / probability r t h where
  start h := by simpa [probability] using hs1
  nonneg t h := div_nonneg (Finset.sum_nonneg fun θ _ =>
    mul_nonneg (hs θ).le (probability_pos (he θ) t h).le) (probability_pos hr t h).le
  fair t h := by
    have hP := probability_pos hr t h
    have h1 : ∀ o, r t h o * ((∑ θ, share θ * probability (e θ) (t + 1) (Fin.snoc h o)) /
        probability r (t + 1) (Fin.snoc h o)) =
        (∑ θ, share θ * probability (e θ) t h * e θ t h o) / probability r t h := fun o => by
      have h2 := hr.pos t h o
      simp only [probability_snoc, ← mul_assoc]
      field_simp
    simp only [h1]
    rw [← Finset.sum_div, Finset.sum_comm]
    refine le_of_eq (congrArg (· / _) (Finset.sum_congr rfl fun θ _ => ?_))
    rw [← Finset.mul_sum, (he θ).sum_one, mul_one]

open Classical in
/-- **Bad Luck Has No Author**: let `r` be the true chances, and let any ideas be listed beforehand,
with shares that add up to at most `1`. The chance that one of them ever explains the past better
than the truth by more than its description length plus `log (1 / δ)` is at most `δ`. -/
theorem luck_has_no_author {r : Chances O} (hr : Proper r) {e : Θ → Chances O}
    (he : ∀ θ, Proper (e θ)) {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T) (θ : Θ),
      Real.log (1 / share θ) + Real.log (1 / δ) ≤
        Real.log (probability (e θ) t (upTo ht h) / probability r t (upTo ht h))),
      probability r T h ≤ δ := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hr T h).le) (truth_survives hr (list_evidence hr he hs hs1) hδ T)
  obtain ⟨t, ht, θ, h1⟩ := (Finset.mem_filter.mp hh).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, t, ht, ?_⟩
  have hsθ := hs θ
  have hP := probability_pos hr t (upTo ht h)
  rw [← Real.log_mul (by positivity) (by positivity), Real.log_le_log_iff (by positivity)
    (div_pos (probability_pos (he θ) _ _) hP), one_div_mul_eq_div, div_le_iff₀' hsθ] at h1
  refine h1.trans (le_trans (le_of_eq (mul_div_assoc _ _ _).symm)
    (div_le_div_of_nonneg_right ?_ hP.le))
  exact Finset.single_le_sum (f := fun θ => share θ * probability (e θ) t (upTo ht h))
    (fun j _ => mul_nonneg (hs j).le (probability_pos (he j) _ _).le) (Finset.mem_univ θ)

/-- The chances that `r` and `r'` give to runs become less and less alike, if they always give
chances to the next outcome that differ by a margin. -/
private theorem sum_sqrt_le {r r' : Chances O} (hr : Proper r) (hr' : Proper r') {ρ : ℝ}
    (hρ : ∀ t h, affinity r r' t h ≤ ρ) (h0 : 0 ≤ ρ) (T : ℕ) :
    ∑ h : Fin T → O, √(probability r T h * probability r' T h) ≤ ρ ^ T := by
  induction T with
  | zero => simp [probability]
  | succ T ih =>
    rw [← (Fin.snocEquiv fun _ => O).sum_comp, Fintype.sum_prod_type_right]
    have h1 : ∀ (h : Fin T → O), ∑ o, √(probability r (T + 1) (Fin.snoc h o) *
        probability r' (T + 1) (Fin.snoc h o)) =
        √(probability r T h * probability r' T h) * affinity r r' T h := fun h => by
      rw [affinity, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [probability_snoc, probability_snoc, ← Real.sqrt_mul
        (mul_pos (probability_pos hr T h) (probability_pos hr' T h)).le]
      congr 1
      ring
    refine (Finset.sum_le_sum fun h _ => (h1 h).le.trans
      (mul_le_mul_of_nonneg_left (hρ T h) (Real.sqrt_nonneg _))).trans ?_
    rw [← Finset.sum_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right ih h0

open Classical in
/-- **An Unlisted Truth Shocks for Ever**: if every listed idea always differs from the true chances
`r` by a margin, `ρ < 1`, then the avoidable surprise grows in proportion to time. The chance that
it is at most `x` after `T` rounds is at most a constant times `ρ ^ T * exp (x / 2)`. -/
theorem unlisted_truth {r : Chances O} (hr : Proper r) {e : Θ → Chances O}
    (he : ∀ θ, Proper (e θ)) {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ = 1)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ∀ θ t h, affinity r (e θ) t h ≤ ρ) (x : ℝ) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
      revision share (fun θ => probability (e θ) T h) +
        missing share (fun θ => probability (e θ) T h) (probability r T h) ≤ x),
      probability r T h ≤ (∑ θ, √(share θ)) * ρ ^ T * Real.exp (x / 2) := by
  have h1 : ∀ h ∈ Finset.univ.filter (fun h : Fin T → O =>
      revision share (fun θ => probability (e θ) T h) +
        missing share (fun θ => probability (e θ) T h) (probability r T h) ≤ x),
      probability r T h ≤ Real.exp (x / 2) *
        ∑ θ, √(share θ) * √(probability r T h * probability (e θ) T h) := fun h hh => by
    have hP := probability_pos hr T h
    have hI := ideas_run he hs hs1 T h
    have hQ := hI.price_pos
    have h2 := three_causes hI hP
    have h3 := (Finset.mem_filter.mp hh).2
    rw [one_div, one_div, Real.log_inv, Real.log_inv] at h2
    -- So the true chance is at most `exp x` times the price.
    have h4 : probability r T h ≤ Real.exp x * priceOf share fun θ => probability (e θ) T h := by
      rw [← Real.log_le_log_iff hP (mul_pos (Real.exp_pos x) hQ),
        Real.log_mul (Real.exp_pos x).ne' hQ.ne', Real.log_exp]
      linarith
    have h5 : probability r T h ≤ Real.exp (x / 2) *
        √(probability r T h * priceOf share fun θ => probability (e θ) T h) := by
      rw [← Real.sqrt_sq (Real.exp_pos (x / 2)).le, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ x two_ne_zero]
      nlinarith [mul_le_mul_of_nonneg_left h4 hP.le]
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [priceOf, Finset.mul_sum]
    have h6 : ∀ u : Finset Θ, √(∑ θ ∈ u, probability r T h * (share θ * probability (e θ) T h)) ≤
        ∑ θ ∈ u, √(share θ) * √(probability r T h * probability (e θ) T h) := fun u => by
      induction u using Finset.induction_on with
      | empty => simp
      | insert θ u hθ ih =>
        rw [Finset.sum_insert hθ, Finset.sum_insert hθ]
        have h7 : ∀ j, 0 ≤ probability r T h * (share j * probability (e j) T h) := fun j =>
          mul_nonneg hP.le (mul_nonneg (hs j).le (probability_pos (he j) T h).le)
        have h8 : √(probability r T h * (share θ * probability (e θ) T h)) =
            √(share θ) * √(probability r T h * probability (e θ) T h) := by
          rw [← Real.sqrt_mul (hs θ).le]
          congr 1
          ring
        refine le_trans ?_ (add_le_add h8.le ih)
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt (h7 θ), Real.sq_sqrt (Finset.sum_nonneg fun j _ => h7 j)]
        have h9 := mul_nonneg (Real.sqrt_nonneg (probability r T h * (share θ *
          probability (e θ) T h))) (Real.sqrt_nonneg (∑ j ∈ u, probability r T h *
          (share j * probability (e j) T h)))
        linarith
    exact h6 Finset.univ
  refine (Finset.sum_le_sum h1).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun h _ _ => mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg
      fun θ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_comm, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_sqrt_le hr (he θ) (hρ θ) h0 T) (Real.sqrt_nonneg _)

end Causes

end Rati.Market
