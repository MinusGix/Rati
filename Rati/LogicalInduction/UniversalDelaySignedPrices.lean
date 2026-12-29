/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDelay

/-!
# Safe markets on both sides of the delayed dictionary

Give every scenario both signs, with one sign applying to all payoffs.
Zero prices are now safe for the full language. On the dictionary, half
the original market still has finite depth and bounded variation.
Each original claim still has an eventually exact copy.
-/

namespace Rati.LogicalInduction.Universal.Delayed.Signed

open Finset

noncomputable section

abbrev State := Scenario × Bool

def stream : WorldStream State where
  atDay i := {w | w.1 ∈ Delayed.stream.atDay i}
  anti _ _ h _ hw := Delayed.stream.anti h hw

theorem live (i : ℕ) : (stream.atDay i).Nonempty := by
  obtain ⟨w, hw⟩ := Delayed.live i
  exact ⟨(w, true), hw⟩

variable {Φ : Type*} {i : ℕ} {w : State}

def signed (f : Scenario → Φ → ℚ) (w : State) : Φ → ℚ :=
  (if w.2 then (1 : ℚ) else -1) • f w.1

def payoff := signed Delayed.payoff
def report := signed Delayed.report

theorem absolute (f : Scenario → Φ → ℚ) (w : State) (q : Portfolio Φ ℚ) :
    |value (signed f w) q| = |value (f w.1) q| := by
  rw [signed, value_smul_left, abs_mul]
  split <;> simp

theorem bounded (hw : w ∈ stream.atDay i) (x : Full) : |payoff w x| ≤ 15 := by
  rw [payoff, signed, Pi.smul_apply, smul_eq_mul, abs_mul]
  split <;> simpa using Delayed.bounded (w := w.1) hw x

@[simp] theorem reduced : Dictionary.payoff payoff books = report := by
  funext w b
  rw [Dictionary.payoff, books, value_single, one_mul]
  rfl

theorem same (x : Full) (le : release x ≤ i) (hw : w ∈ stream.atDay i) :
    payoff w x = report w (copy x) := by
  simp only [payoff, report, signed, Pi.smul_apply, Delayed.same x le (w := w.1) hw]

theorem eventuallySpans : Dictionary.EventuallySpans stream payoff books := by
  intro i q _ _ _
  let f (x : Full) : Portfolio Book ℚ := Finsupp.single (copy x) 1
  refine ⟨max i (q.support.sup release), le_max_left .., Finsupp.linearCombination ℚ f q,
    0, fun v hv => ?_⟩
  rw [zero_add, reduced, Dictionary.value_combination]
  refine value_congr fun x hx => ?_
  rw [show f x = Finsupp.single (copy x) 1 from rfl, value_single, one_mul]
  exact same x ((le_sup (f := release) hx).trans (le_max_right ..)) hv

/-- On the signed scenarios any lower bound also gives an upper bound. -/
private theorem upper {f : Scenario → Φ → ℚ} {q : Portfolio Φ ℚ} {b : ℚ}
    (low : ∀ v ∈ stream.atDay i, b ≤ value (signed f v) q) (hw : w ∈ stream.atDay i) :
    value (signed f w) q ≤ -b := by
  have h := low (w.1, !w.2) hw
  have eq : value (signed f (w.1, !w.2)) q = -value (signed f w) q := by
    rw [signed, signed, value_smul_left, value_smul_left]
    cases w with | mk v d => cases d <;> simp
  rw [eq] at h
  linarith

theorem zero_center (i : ℕ) : Centered (stream.atDay i) payoff 0 1 := by
  rw [centered_floor_iff]
  intro q b low w hw
  rw [value_zero_left]
  have high : value (payoff w) q ≤ -b := upper low hw
  linarith

theorem zero_safe : IsLogicalInductorStream stream payoff Set.univ 0 :=
  li_of_eventually_centered (N := 0) (fun x => ⟨15, fun _ h => bounded h x⟩)
    (fun n _ => zero_center n)

/-- The dictionary puts half its weight on the original forecast. -/
def market : Market Book ℚ := fun i => (1/2 : ℚ) • Delayed.market i

theorem second_price (i j : ℕ) : market i (.inl (1, j)) = 1/4 := by
  norm_num [market, Delayed.market, mark_one]

/-- The unsigned quote respects the signed lower bound. Mixing in
zero leaves enough room to cover the opposite sign too. -/
theorem depth (i : ℕ) : Centered (stream.atDay i) report (market i) 3 := by
  rw [centered_floor_iff]
  intro q b low w hw
  have high : value (report w) q ≤ -b := upper low hw
  have ok := (Delayed.depth i).respects (by norm_num) (Within.refl _ _ _ (by norm_num))
  have floor := ok q b (fun v hv => by
    simpa [report, signed] using low (v, true) hv) (Delayed.live i)
  rw [market, value_smul_left]
  linarith

theorem variation : VariationAt stream report market 0 1 := by
  intro n hn _ H width
  have old := Delayed.variation n hn (Delayed.live n) H (fun i hi => by
    intro v hv u hu
    simpa [report, signed] using width i hi (v, true) hv (u, true) hu)
  have change (i : ℕ) : |tick market i (H i)| = 1/2 * |tick Delayed.market i (H i)| := by
    rw [tick, market, market, value_smul_left, value_smul_left, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℚ) < 1/2)]
    rfl
  simp only [change, ← mul_sum]
  linarith

theorem safe : IsLogicalInductorStream stream report Set.univ market :=
  unrestricted_iff.mpr ⟨fun i => (depth i).finiteUpside, ⟨0, 3, by norm_num,
    fun i _ => depth i⟩, 0, 1, variation⟩

theorem safe_books : IsLogicalInductorStream stream (Dictionary.payoff payoff books)
    Set.univ market := by rw [reduced]; exact safe

end
end Rati.LogicalInduction.Universal.Delayed.Signed
