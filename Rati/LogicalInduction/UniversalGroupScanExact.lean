/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupScanWindow

/-!
# Exact replies suffice to test a fixed scan

On each date replace the single observed coordinate by its clipped reply.
On a live coordinate, this is a small perturbation in the unit-spread norm.
On a silent coordinate, both the clipped answer and the original price
are eventually zero. The perturbed market therefore remains safe, and
its exact transcript produces exactly the original noisy decoder output.

This reduction needs neither a computable schedule nor a presentation of
the evidence. It keeps the given schedule unchanged.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream (ℕ → R)} {P Q : Market ℕ R} {y : ℕ → R} {block : ℕ → ℕ}

/-- Replace only today's sampled quote by its clipped answer. -/
private def substitute (P : Market ℕ R) (y : ℕ → R) (i : ℕ) : ℕ → R :=
  P i + Pi.single (Refresh.slot i) (clip y i - P i (Refresh.slot i))

private theorem substitute_output (P : Market ℕ R) (y : ℕ → R) (block : ℕ → ℕ) :
    decode block ((Refresh.coordinates R).truthful (substitute P y)) = decode block y := by
  have reply (i : ℕ) : (Refresh.coordinates R).truthful (substitute P y) i = clip y i := by
    rw [Probe.truthful_eq]
    simp [Refresh.coordinates, Probe.questions, Probe.scan, substitute, Refresh.slot]
  have same (i) : clip ((Refresh.coordinates R).truthful (substitute P y)) i = clip y i := by
    rw [clip, reply]
    unfold clip
    split <;> simp_all
  funext i j
  simp only [decode, Function.comp_apply, snapshot, same]

omit [IsStrictOrderedRing R] in
private theorem accepted_error (accept : (Refresh.coordinates R).Accepts P y) (i : ℕ) :
    |y i - P i (Refresh.slot i)| ≤ (1 / 2 : R) ^ i := by
  simpa only [Refresh.coordinates, Probe.scan, Probe.questions, value_single, one_mul,
    Refresh.slot] using accept i

private theorem clipped_error (accept : (Refresh.coordinates R).Accepts P y) (i : ℕ) :
    |clip y i - P i (Refresh.slot i)| ≤ 2 * (1 / 2 : R) ^ i := by
  have err := accepted_error accept i
  unfold clip
  split
  · next small =>
    have triangle := abs_sub_le 0 (y i) (P i (Refresh.slot i))
    rw [zero_sub (y i), abs_neg] at triangle
    linarith
  linarith [abs_nonneg (y i - P i (Refresh.slot i))]

private theorem substitute_close (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (accept : (Refresh.coordinates R).Accepts P y)
    {m : ℕ} {K : R} (depth : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K) :
    Close W eval P (substitute P y) := by
  refine ⟨m, _, (Refresh.dyadic_cost R).scale (show (0 : R) ≤ 2 by norm_num), ?_⟩
  intro i hi q d nn width
  let j := Refresh.slot i
  obtain ⟨v, hv⟩ := live i
  have zero : (0 : ℕ → R) ∈ W.atDay i :=
    boxes.fill i _ hv _ (by simp) (fun _ _ => rfl)
  rw [abs_sub_comm, substitute, value_add_left, add_sub_cancel_left, value_single_left]
  by_cases on : ∃ w ∈ W.atDay i, w j ≠ 0
  · obtain ⟨w, hw, ne⟩ := on
    have unit : Pi.single j (1 : R) ∈ W.atDay i := by
      apply boxes.fill i w hw
      · intro t
        by_cases eq : t = j
        · simp [eq]
        simp [Pi.single_eq_of_ne eq]
      exact fun t h => Pi.single_eq_of_ne (show t ≠ j from fun eq => ne (eq ▸ h)) _
    have lo := width _ zero _ unit
    have up := width _ unit _ zero
    simp only [eval, id_eq, value_zero_left, value_single_left, mul_one] at lo up
    have size : |q j| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, mul_comm]
    exact mul_le_mul (clipped_error accept i) size (abs_nonneg _) (by positivity)
  have silent : Spread (W.atDay i) eval (Finsupp.single j 1) 0 := by
    push Not at on
    intro w hw z hz
    simp [eval, on w hw, on z hz]
  have price := (depth i hi).abs_le_spread silent le_rfl _ zero
  have eq : P i (Refresh.slot i) = 0 := by simpa [eval, value_zero_left] using price
  have err : |y i| ≤ (1 / 2 : R) ^ i := by
    simpa [eq] using accepted_error accept i
  rw [clip, ite_eq_left err, eq, sub_zero, mul_zero, abs_zero]
  positivity

variable [Archimedean R]

/-- Every noisy output equals the output from the exact transcript
of some safe market at finite total distance from the target. -/
theorem exact_output (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (accept : (Refresh.coordinates R).Accepts P y) :
    ∃ Q, IsLogicalInductorStream W eval Set.univ Q ∧ Close W eval P Q ∧
      ∀ block, decode block ((Refresh.coordinates R).truthful Q) = decode block y := by
  obtain ⟨_, _, _, deep⟩ := depth_of_li safe
  have near := substitute_close boxes live accept deep
  exact ⟨_, near.safe_iff.mp safe, near, substitute_output P y⟩

/-- For any compatible transcript, finite variation of the output
already forces agreement. Each individual claim is reread arbitrarily
late and the displacement of its true quote vanishes. -/
theorem decode_of_variation (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (late : ∀ j, j < block j) (safe : IsLogicalInductorStream W eval Set.univ P)
    (accept : (Refresh.coordinates R).Accepts P y) (var : FiniteVariation W eval (decode block y)) :
    IsLogicalInductorStream W eval Set.univ (decode block y) ∧
      Approaches W eval P (decode block y) := by
  refine reconstruct live safe (fun j => ⟨0, 2, zero_le_two, boxes.width 0 j⟩) var ?_
  intro j m ε pos
  have tiny : 0 < ε / 4 := by positivity
  obtain ⟨a, small⟩ := exists_pow_lt_of_lt_one tiny (show (1 / 2 : R) < 1 by norm_num)
  obtain ⟨k, after, quiet⟩ := (variation_of_li safe).small (max m (max a (block j))) tiny
  obtain ⟨km, ka, enabled⟩ := (max_le_iff.mp after).imp_right max_le_iff.mp
  have active := (late j).trans_le enabled
  let i := readDate k j
  have early : k ≤ i := (rounds.id_le k).trans (read_bounds active).1
  have le : i ≤ roundEnd (k + 1) :=
    (read_bounds active).2.le.trans (start_le_end _)
  refine ⟨roundEnd (k + 1), km.trans (early.trans le), ?_⟩
  simp only [decode, Function.comp_apply, last_roundEnd, snapshot, ite_eq_left enabled]
  have shift := (quiet.later early).distance_nonneg le (live _) zero_le_two (boxes.width i j)
  simp only [value_single, one_mul] at shift
  have err := clipped_error accept i
  rw [show Refresh.slot i = j from slot_date k j, abs_sub_comm] at err
  have cost : (1 / 2 : R) ^ i < ε / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (ka.trans early)).trans_lt small
  apply (abs_sub_le _ (P i j) _).trans
  change _ + |P i j - clip y i| ≤ _
  linarith only [shift, err, cost]

/-- Testing just output variation on exact transcripts is sufficient. -/
theorem decodes_iff_exact_variation (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (late : ∀ j, j < block j) :
    (Refresh.coordinates R).Decodes W eval (decode block) ↔
      ∀ P, IsLogicalInductorStream W eval Set.univ P →
        FiniteVariation W eval (decode block ((Refresh.coordinates R).truthful P)) := by
  refine ⟨fun dec P safe => variation_of_li (dec.2 P safe _ ((Refresh.valid R).accepts _)).1,
    fun exactVar => ⟨causal late, fun P safe y accept => ?_⟩⟩
  obtain ⟨Q, good, _, same⟩ := exact_output boxes live safe accept
  apply decode_of_variation boxes live late safe accept
  rw [← same block]
  exact exactVar Q good

/-- **Exact-to-noisy equivalence for one fixed schedule.** On live
signed boxes, output safety on exact transcripts entails safety and
relative agreement on every admissible noisy transcript. -/
theorem decodes_iff_exact (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (late : ∀ j, j < block j) :
    (Refresh.coordinates R).Decodes W eval (decode block) ↔
      ∀ P, IsLogicalInductorStream W eval Set.univ P →
        IsLogicalInductorStream W eval Set.univ
          (decode block ((Refresh.coordinates R).truthful P)) :=
  ⟨fun dec P safe => (dec.2 P safe _ ((Refresh.valid R).accepts _)).1,
    fun good => (decodes_iff_exact_variation boxes live late).mpr
      fun P safe => variation_of_li (good P safe)⟩

end Rati.LogicalInduction.Universal.Groups
