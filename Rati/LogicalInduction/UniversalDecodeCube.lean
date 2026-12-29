/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDensityExactGap
import Rati.LogicalInduction.UniversalProbeLocal

/-!
# No causal decoder for the entire coordinate cube

A static safe target quotes either half or minus half on each claim.
A price vector depending locally on the target bits already occurs on
some finite-support bitstream. Thus all possible daily predictions
occur in one countable list. Diagonalizing against this list produces
one target with errors of at least half on arbitrarily large coordinates
every day. Adaptive finite portfolios and exact answers still obey
the local dependence condition.
-/

namespace Rati.LogicalInduction.Universal.Dictionary.ExactGap

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A constant price path with an independently chosen sign for each claim. -/
def target (R : Type*) [Field R] (x : ℕ → Bool) : Market ℕ R :=
  fun _ j => if x j then 1 / 2 else -(1 / 2)

theorem target_center (x : ℕ → Bool) (i : ℕ) :
    Centered ((stream R).atDay i) eval (target R x i) 3 := by
  rw [centered_floor_iff]
  intro q b low w hw
  have high := centered_floor_iff.mp (zero_center i) q b low w hw
  rw [value_zero_left] at high
  have twice : (2 : R) • target R x i ∈ (stream R).atDay i := by
    intro j
    cases h : x j <;> norm_num [target, h]
  have floor : b ≤ value ((2 : R) • target R x i) q := low _ twice
  rw [value_smul_left] at floor
  linarith

theorem target_safe (x : ℕ → Bool) :
    IsLogicalInductorStream (stream R) eval Set.univ (target R x) :=
  li_of_centered (target_center x 0)

/-- The number of initial bits needed may depend on both the path and
the date. Only the whole output vector for this one date must be fixed. -/
def LocalRead (L : (ℕ → Bool) → Market ℕ R) : Prop :=
  ∀ x i, ∃ k, ∀ y, (∀ j < k, x j = y j) → L x i = L y i

/-- Enumerate dates paired with finite-support inputs. Repeat every
pair at arbitrarily large indices and oppose its prediction there. -/
theorem local_gap {L : (ℕ → Bool) → Market ℕ R} (depends : LocalRead L) :
    ∃ x, ∀ i m, ∃ j ≥ m, 1 / 2 ≤ |target R x i j - L x i j| := by
  obtain ⟨code, onto⟩ := exists_surjective_nat (ℕ × Finset ℕ)
  let bits (s : Finset ℕ) (j : ℕ) := decide (j ∈ s)
  let z (j : ℕ) :=
    let pair := code (Nat.unpair j).1
    L (bits pair.2) pair.1 j
  let x (j : ℕ) := decide (z j < 0)
  refine ⟨x, fun i m => ?_⟩
  obtain ⟨k, fixed⟩ := depends x i
  let s := (range k).filter fun j => x j
  have same : L x i = L (bits s) i := by
    apply fixed
    intro j hj
    simp [bits, s, hj]
  obtain ⟨n, hit⟩ := onto (i, s)
  let j := Nat.pair n m
  have eq : z j = L x i j := by
    simp only [z, j, Nat.unpair_pair, hit, same]
  refine ⟨j, Nat.right_le_pair .., ?_⟩
  rw [← eq]
  by_cases negative : z j < 0
  · simp only [target, x, decide_eq_true negative, ↓reduceIte]
    exact le_trans (by linarith) (le_abs_self _)
  simp only [target, x, decide_eq_false negative, Bool.false_eq_true, ↓reduceIte]
  exact le_trans (by linarith) (neg_le_abs _)

theorem not_approaches_of_gap {P Q : Market ℕ R}
    (errors : ∀ i m, ∃ j ≥ m, 1 / 2 ≤ |P i j - Q i j|) :
    ¬ Approaches (stream R) eval P Q := by
  intro near
  obtain ⟨i, small⟩ := near (1 / 8) (by norm_num)
  obtain ⟨j, _, gap⟩ := errors i 0
  have width : Spread ((stream R).atDay i) eval (e j) 2 := by
    intro w hw v hv
    simp only [e, value_single, one_mul, eval, id_eq]
    linarith [(abs_le.mp (hw j)).2, (abs_le.mp (hv j)).1]
  have bound := small i le_rfl _ 2 zero_lt_two.le width
  simp only [e, value_single, one_mul] at bound
  linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A finite transcript is fixed once all the coordinates in the
questions asked along that transcript are fixed. -/
theorem truthful_local (probe : Probe ℕ R) (x : ℕ → Bool) (i : ℕ) :
    ∃ k, ∀ y, (∀ j < k, x j = y j) → ∀ d ≤ i,
      probe.truthful (target R x) d = probe.truthful (target R y) d := by
  obtain ⟨k, same⟩ := probe.truthful_local (target R x) i
  refine ⟨k, fun y agree => same _ ?_⟩
  intro d _ j hj
  simp only [target, agree j hj]

section Decoding

variable (probe : Probe ℕ R) (D : (ℕ → R) → Market ℕ R)
  (online : ∀ y z i, (∀ j ≤ i, y j = z j) → D y i = D z i)

include online

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem decoder_local : LocalRead (fun x => D (probe.truthful (target R x))) := by
  intro x i
  obtain ⟨k, same⟩ := truthful_local probe x i
  exact ⟨k, fun y agree => online _ _ i (same y agree)⟩

/-- A single safe target defeats the decoder every day, even on the
exact replies to the decoder's adaptive observer. -/
theorem decoder_gap :
    ∃ x, ∀ i m, ∃ j ≥ m,
      1 / 2 ≤ |target R x i j - D (probe.truthful (target R x)) i j| :=
  local_gap (decoder_local probe D online)

end Decoding

/-- An admissible transcript on which causal reconstruction fails.
This holds for every valid probe, including identifying probes. -/
theorem no_decoder (probe : Probe ℕ R) (valid : probe.Valid)
    (D : (ℕ → R) → Market ℕ R)
    (online : ∀ y z i, (∀ j ≤ i, y j = z j) → D y i = D z i) :
    ∃ P y, IsLogicalInductorStream (stream R) eval Set.univ P ∧
      probe.Accepts P y ∧ ¬ Approaches (stream R) eval P (D y) := by
  obtain ⟨x, errors⟩ := decoder_gap probe D online
  exact ⟨target R x, _, target_safe x, valid.accepts _, not_approaches_of_gap errors⟩

/-- For safe outputs, even convergence at a separate rate for each
fixed claim would imply the relative agreement ruled out above. -/
theorem no_safe_pointwise [Archimedean R] (probe : Probe ℕ R) (valid : probe.Valid)
    (D : (ℕ → R) → Market ℕ R)
    (online : ∀ y z i, (∀ j ≤ i, y j = z j) → D y i = D z i) :
    ∃ P y, IsLogicalInductorStream (stream R) eval Set.univ P ∧ probe.Accepts P y ∧
      ¬ (IsLogicalInductorStream (stream R) eval Set.univ (D y) ∧
        ∀ j (ε : R), 0 < ε → ∃ n, ∀ i ≥ n, |P i j - D y i j| ≤ ε) := by
  obtain ⟨P, y, safe, answers, far⟩ := no_decoder probe valid D online
  exact ⟨P, y, safe, answers, fun h => far (approaches_of_claims live safe h.1 h.2)⟩

end Rati.LogicalInduction.Universal.Dictionary.ExactGap
