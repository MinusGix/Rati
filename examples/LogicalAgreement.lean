/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalChanges
import Rati.LogicalInduction.UniversalFixedTests
import Rati.LogicalInduction.UniversalPulse
import Rati.LogicalInduction.OpenFrontier

/-!
# Agreement and persistence on countably many claims

In both streams claim `i` settles by day `i + 1`, with exactly one
permanent world. Every fixed portfolio thus settles after finitely many
days. With symmetric uncertainty, safe prices exist and must agree in
relative units, though the total disagreement can be infinite. With
one-sided uncertainty the exact final prices pass every fixed test,
yet a moving sequence of bets exploits them.
-/

namespace LogicalAgreementExamples

open Rati.LogicalInduction Universal

/-- A date after all the claims in the finite support have settled. -/
private theorem settles {World : Type*} {W : WorldStream World} {eval : World → ℕ → ℚ}
    {p : ℕ → ℚ} (release : ∀ n, ∀ w ∈ W.atDay n, ∀ i < n, eval w i = p i)
    (q : Portfolio ℕ ℚ) (m : ℕ) :
    ∃ n ≥ m, ∀ w ∈ W.atDay n, value (eval w) q = value p q := by
  refine ⟨max m (q.support.sup id + 1), le_max_left .., fun w hw => value_congr ?_⟩
  intro i hi
  have le : i ≤ q.support.sup id := Finset.le_sup (f := id) hi
  exact release _ w hw i ((Nat.lt_succ_of_le le).trans_le (le_max_right ..))

private theorem fixed {World : Type*} {W : WorldStream World} {eval : World → ℕ → ℚ}
    {p : ℕ → ℚ} (release : ∀ n, ∀ w ∈ W.atDay n, ∀ i < n, eval w i = p i) :
    Resolves W eval ∧ FixedTests W eval (fun _ => p) := by
  constructor
  · intro m q _ ε pos
    obtain ⟨n, hn, eq⟩ := settles release q m
    refine ⟨n, hn, fun v hv w hw => ?_⟩
    rw [eq v hv, eq w hw, sub_self]
    exact pos.le
  · refine ⟨1, le_rfl, fun q b m => ?_⟩
    obtain ⟨n, hn, eq⟩ := settles release q m
    exact ⟨n, hn, fun _ w hw => by rw [eq w hw, one_mul]⟩

namespace Symmetric

abbrev World := Option (ℕ × Bool)

private def possible (n : ℕ) : World → Prop
  | none => True
  | some (j, _) => n ≤ j

def evidence : WorldStream World where
  atDay n := {w | possible n w}
  anti := by
    rintro m n le (_ | ⟨j, b⟩) hw
    · trivial
    · exact le.trans hw

/-- A nonpermanent world assigns a single claim a payoff of `1` or `-1`. -/
def payoff : World → ℕ → ℚ
  | none, _ => 0
  | some (j, b), i => if j = i then (if b then 1 else -1) else 0

theorem live (n : ℕ) : (evidence.atDay n).Nonempty := ⟨none, trivial⟩

theorem survivor : evidence.limit = {none} := by
  ext w
  constructor
  · intro hw
    rcases w with _ | ⟨j, b⟩
    · rfl
    · exact (Nat.not_succ_le_self j (evidence.limit_subset (j + 1) hw)).elim
  · rintro rfl
    exact Set.mem_iInter.mpr fun _ => trivial

private theorem choices (w : World) (i : ℕ) : payoff w i ∈ ({-1, 0, 1} : Set ℚ) := by
  rcases w with _ | ⟨j, b⟩
  · simp [payoff]
  · by_cases eq : j = i <;> cases b <;> simp [payoff, eq]

/-- Three distinct payoffs are possible for every open claim. -/
theorem three {n i : ℕ} (active : n ≤ i) :
    (fun w => payoff w i) '' evidence.atDay n = {-1, 0, 1} := by
  ext r
  constructor
  · rintro ⟨w, _, rfl⟩
    exact choices w i
  · rintro (rfl | rfl | rfl)
    · exact ⟨some (i, false), active, by simp [payoff]⟩
    · exact ⟨none, trivial, rfl⟩
    · exact ⟨some (i, true), active, by simp [payoff]⟩

theorem release (n : ℕ) (w : World) (hw : w ∈ evidence.atDay n) (i : ℕ) (hi : i < n) :
    payoff w i = 0 := by
  rcases w with _ | ⟨j, b⟩
  · rfl
  · exact ite_eq_right (hi.trans_le (show n ≤ j from hw)).ne'

theorem resolves : Resolves evidence payoff := (fixed (p := 0) release).1

private theorem bounded (w : World) (i : ℕ) : |payoff w i| ≤ 1 := by
  rcases choices w i with low | mid | high
  · rw [show payoff w i = -1 from low]
    norm_num
  · rw [show payoff w i = 0 from mid]
    norm_num
  · rw [show payoff w i = 1 from high]
    norm_num

private def opposite : World → World
  | none => none
  | some (j, b) => some (j, !b)

theorem centered (n : ℕ) : Centered (evidence.atDay n) payoff 0 1 := by
  intro q risk w hw
  have other : opposite w ∈ evidence.atDay n := by
    rcases w with _ | ⟨j, b⟩ <;> exact hw
  have eq : payoff (opposite w) = (-1 : ℚ) • payoff w := by
    funext i
    rcases w with _ | ⟨j, b⟩
    · simp [payoff, opposite]
    · by_cases e : j = i <;> cases b <;> simp [payoff, opposite, e]
  have lower := risk _ other
  rw [profit_value, eq, value_smul_left, value_zero_left, sub_zero] at lower
  rw [profit_value, value_zero_left, sub_zero]
  linarith

theorem safe : IsLogicalInductorStream evidence payoff Set.univ 0 :=
  (fixed_iff (W := evidence) (eval := payoff) (fun i => ⟨1, fun w _ => bounded w i⟩) 0).mpr
    ⟨0, 1, fun n _ => centered n⟩

/-- For a proposed waiting time `L` beginning at `m`, use the claim
that will settle one date after `m + L`. -/
theorem no_contraction : ¬ Contracts evidence payoff := by
  rintro ⟨L, m, halves⟩
  let q : Portfolio ℕ ℚ := Finsupp.single (m + L) (1 / 2)
  have unit : Spread (evidence.atDay m) payoff q 1 := by
    intro v _ w _
    unfold q
    rw [value_single, value_single]
    linarith [(abs_le.mp (bounded v (m + L))).2, (abs_le.mp (bounded w (m + L))).1]
  have active (b : Bool) : some (m + L, b) ∈ evidence.atDay (m + L) := Nat.le_refl (m + L)
  have bad := halves m le_rfl q unit _ (active true) _ (active false)
  norm_num [q, value_single, payoff] at bad

/-- Consensus still permits unbounded total relative disagreement. -/
theorem agreement :
    evidence.limit = {none} ∧ (∀ n, (evidence.atDay n).Nonempty) ∧
    (∀ n i, n ≤ i → (fun w => payoff w i) '' evidence.atDay n = {-1, 0, 1}) ∧
    IsLogicalInductorStream evidence payoff Set.univ 0 ∧ Resolves evidence payoff ∧
    Consensus evidence payoff ∧ Persists evidence payoff ∧ ¬ Contracts evidence payoff ∧
    ∃ Q, IsLogicalInductorStream evidence payoff Set.univ Q ∧
      Approaches evidence payoff 0 Q ∧ ¬ Close evidence payoff 0 Q :=
  ⟨survivor, live, fun _ _ => three, safe, resolves, resolves.consensus live, persists_of_safe safe,
    no_contraction, far_approaching_of_not_contracts safe no_contraction⟩

end Symmetric

namespace Bits

open OpenFrontier

/-- Publish the payoff of the unique permanent world every day. -/
def prices : Market ℕ ℚ := fun _ _ => 1

theorem all_true (n : ℕ) : (fun _ => true) ∈ bits.atDay n := fun _ _ => rfl

theorem survivor : bits.limit = {fun _ => true} := by
  ext w
  constructor
  · intro hw
    exact funext fun i => bits.limit_subset (i + 1) hw i (Nat.lt_succ_self i)
  · rintro rfl
    exact Set.mem_iInter.mpr all_true

theorem release (n : ℕ) (w : ℕ → Bool) (hw : w ∈ bits.atDay n) (i : ℕ) (hi : i < n) :
    bitPayoff w i = 1 := by simp [bitPayoff, hw i hi]

theorem local_caps (n : ℕ) : FiniteUpside (bits.atDay n) bitPayoff Set.univ := by
  apply finiteUpside_of_bounded
  intro i
  refine ⟨1, fun w _ => ?_⟩
  unfold bitPayoff
  split <;> norm_num

theorem feasible : Feasible bits bitPayoff prices := by
  refine ⟨0, fun i _ q b low _ => ?_⟩
  have eq : prices i = bitPayoff (fun _ => true) := by
    funext j
    simp [prices, bitPayoff]
  rw [eq]
  exact low _ (all_true i)

theorem still : FiniteVariation bits bitPayoff prices := by
  unfold prices
  refine ⟨0, 0, fun _ _ _ _ _ => ?_⟩
  simp [tick]

/-- Short the claim about to settle. On the opening date this can
pay zero above the floor or one above it. One day later only the floor
is possible. No finite persistence factor can cover this loss. -/
theorem no_persistence : ¬ Persists bits bitPayoff := by
  rintro ⟨i, D, _, keep⟩
  let q : Portfolio ℕ ℚ := Finsupp.single i (-1)
  have low (w) (_ : w ∈ bits.atDay i) : -1 ≤ value (bitPayoff w) q := by
    unfold q
    rw [value_single, bitPayoff]
    split <;> norm_num
  have high (w) (hw : w ∈ bits.atDay (i + 1)) : value (bitPayoff w) q ≤ -1 := by
    unfold q
    rw [value_single, release _ w hw i (Nat.lt_succ_self i)]
    norm_num
  let w : ℕ → Bool := fun j => decide (j < i)
  have hw : w ∈ bits.atDay i := fun _ hj => decide_eq_true hj
  have bad := keep i le_rfl (i + 1) (Nat.le_succ i) q (-1) (-1) low high w hw
  norm_num [q, value_single, bitPayoff, w] at bad

theorem no_safe_market (P : Market ℕ ℚ) : ¬ IsLogicalInductorStream bits bitPayoff Set.univ P :=
  fun safe => no_persistence (persists_of_safe safe)

/-- At the exact final prices the causal seller exploits the unresolved
claim on each successive day. -/
theorem exploit : ExploitsStream bits bitPayoff prices (seller id prices) := by
  apply seller_exploits
  · intro n w _
    unfold bitPayoff
    split <;> norm_num
  · intro n
    exact ⟨fun i => decide (i < n), fun _ hi => decide_eq_true hi, by simp [bitPayoff]⟩
  · intro ε pos
    exact ⟨0, fun _ _ => sub_lt_self 1 pos⟩

/-- Fixed tests, feasibility and zero price movement can all hold
without even one safe reference market. Consensus here is vacuous. -/
theorem failure :
    bits.limit = {fun _ => true} ∧ Resolves bits bitPayoff ∧ Consensus bits bitPayoff ∧
    (∀ n, FiniteUpside (bits.atDay n) bitPayoff Set.univ) ∧
    FixedTests bits bitPayoff prices ∧ Feasible bits bitPayoff prices ∧
    FiniteVariation bits bitPayoff prices ∧ ¬ Persists bits bitPayoff ∧
    ExploitsStream bits bitPayoff prices (seller id prices) ∧
    ¬ IsLogicalInductorStream bits bitPayoff Set.univ prices := by
  obtain ⟨resolve, tests⟩ := fixed (p := fun _ => 1) release
  have agree := resolve.consensus fun n => ⟨_, all_true n⟩
  exact ⟨survivor, resolve, agree, local_caps, tests, feasible, still, no_persistence,
    exploit, no_safe_market prices⟩

end Bits

end LogicalAgreementExamples
