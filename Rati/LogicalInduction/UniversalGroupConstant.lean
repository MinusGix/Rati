/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupEffective

/-!
# Constant targets on shrinking signed boxes

Every finite portfolio eventually sees just its persistent payoffs.
A fixed price must therefore pass the depth test on those payoffs.
In the other direction, a symmetric enlargement of the payoff set
preserves depth, even with the very same bound.

This transfers constant targets and their reconstructions without a
computable rate of settlement for the changing evidence. The estimates
themselves need not be constant.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream (ℕ → R)} {p : ℕ → R} {K : R} {P Q : Market ℕ R}

/-- On any finite window every surviving pattern is eventually persistent.
The witness date depends on the window, independently of prices. -/
theorem Boxes.settled_mask (boxes : Boxes W) (A : Finset ℕ) :
    ∃ m, ∀ i ≥ m, ∀ w ∈ W.atDay i,
      (fun j => if j ∈ A then w j else 0) ∈ (stream R (persistent W)).atDay 0 := by
  obtain ⟨m, ready⟩ := settles W A
  refine ⟨m, fun i hi w hw => ?_⟩
  let F := A.filter fun j => w j ≠ 0
  have mem : F ∈ persistent W :=
    ready i hi F (filter_subset _ _) ⟨w, hw, fun _ hj => (mem_filter.mp hj).2⟩
  refine ⟨fun j => ?_, F, mem, fun j hj => ?_⟩
  · dsimp only
    split
    · exact boxes.cube i w hw j
    simp
  · dsimp only
    split
    · next on => exact by_contradiction fun nz => hj (mem_filter.mpr ⟨on, nz⟩)
    rfl

/-- Depth on a tail restricts to the permanent supports. The tail
starts at a common date, but the proof can wait longer for each order. -/
theorem Boxes.centered_persistent (boxes : Boxes W) {m : ℕ}
    (deep : ∀ i ≥ m, Centered (W.atDay i) eval p K) :
    Centered ((stream R (persistent W)).atDay 0) eval p K := by
  intro q risk w hw
  obtain ⟨n, done⟩ := boxes.settled_mask q.support
  refine deep (max m n) (le_max_left ..) q ?_ w (boxes.kept _ hw)
  intro v hv
  have low := risk _ (done _ (le_max_right ..) v hv)
  have same : value (fun j => if j ∈ q.support then v j else 0) q = value v q :=
    value_congr fun _ hj => ite_eq_left hj
  simpa only [profit_value, eval, id_eq, same] using low

variable [Archimedean R]

/-- On a nonempty symmetric set of payoffs, any lower bound b also
provides the upper bound -b. Using that upper bound does not weaken
the depth test, even when neither endpoint is attained. -/
theorem centered_signed_iff {s : Set (ℕ → R)} (live : s.Nonempty)
    (flip : ∀ w ∈ s, -w ∈ s) (one : 1 ≤ K) :
    Centered s eval p K ↔ ∀ (q : Portfolio ℕ R) (b : R),
      (∀ v ∈ s, b ≤ value v q) → -b - b ≤ (K + 1) * (value p q - b) := by
  have neg (v : ℕ → R) (q : Portfolio ℕ R) : value (-v) q = -value v q := by
    simpa [value_zero_left] using value_sub_left 0 v q
  rw [centered_floor_iff]
  constructor
  · intro deep q b low
    by_contra! bad
    let δ := -b - b - (K + 1) * (value p q - b)
    have pos : 0 < δ := sub_pos.mpr bad
    have raise (k : ℕ) (v : ℕ → R) (hv : v ∈ s) : b + k * δ ≤ value v q := by
      induction k generalizing v with
      | zero => simpa using low v hv
      | succ k ih =>
        have step := deep q (b + k * δ) ih _ (flip _ hv)
        simp only [eval, id_eq, neg] at step
        have gain := mul_le_mul_of_nonneg_right one (show 0 ≤ (k : R) * δ by positivity)
        rw [Nat.cast_succ]
        unfold δ at *
        linarith only [step, gain]
    obtain ⟨v, hv⟩ := live
    obtain ⟨k, large⟩ := Archimedean.arch (value v q - b + 1) pos
    rw [nsmul_eq_mul] at large
    linarith only [large, raise k v hv]
  intro test q b low v hv
  have bound : b ≤ -value v q := (low _ (flip _ hv)).trans_eq (neg v q)
  change value v q - b ≤ _
  linarith only [bound, test q b low]

/-- Enlarge a symmetric set of worlds while preserving the same bound.
A floor valid on the larger set is valid on the smaller one. -/
theorem centered_extend {s t : Set (ℕ → R)} (live : s.Nonempty) (sub : s ⊆ t)
    (flip : ∀ w ∈ s, -w ∈ s) (flip' : ∀ w ∈ t, -w ∈ t) (one : 1 ≤ K)
    (center : Centered s eval p K) : Centered t eval p K :=
  (centered_signed_iff (live.mono sub) flip' one).mpr fun q b low =>
    (centered_signed_iff live flip one).mp center q b fun w hw => low w (sub hw)

/-- Every price on the permanent supports passes the same depth test
on every date, regardless of any temporary worlds. -/
theorem Boxes.centered_iff (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty) (one : 1 ≤ K) :
    Centered ((stream R (persistent W)).atDay 0) eval p K ↔
      ∀ i, Centered (W.atDay i) eval p K := by
  have base := persistent_nonempty.mpr live
  exact ⟨fun center i => centered_extend ⟨_, available base i⟩ (boxes.kept i)
    (Groups.boxes _ |>.symm i) (boxes.symm i) one center,
    fun deep => boxes.centered_persistent (m := 0) (fun i _ => deep i)⟩

/-- A moving market safe on the permanent supports is safe under the
original evidence as well. Enlarging the world set reduces the class of
unit-spread portfolios used to test variation. -/
theorem Boxes.lift_safe (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream (stream R (persistent W)) eval Set.univ P) :
    IsLogicalInductorStream W eval Set.univ P := by
  obtain ⟨_, ⟨m, d, one, deep⟩, n, V, bounded⟩ := unrestricted_iff.mp safe
  refine unrestricted_iff.mpr ⟨fun i => finiteUpside_of_bounded
    (fun j => ⟨1, fun w hw => boxes.cube i w hw j⟩),
    ⟨m, d, one, fun i hi => (boxes.centered_iff live one).mp (deep i hi) i⟩,
    n, V, fun k hk _ H width => ?_⟩
  exact bounded k hk ⟨_, available (persistent_nonempty.mpr live) k⟩ H
    fun i hi => (width i hi).mono (boxes.kept i)

/-- **Constant-target equivalence.** Waiting separately for the support
of each finite trade works because its price never changes. -/
theorem Boxes.constant_iff (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty) :
    IsLogicalInductorStream W eval Set.univ (fun _ => p) ↔
      IsLogicalInductorStream (stream R (persistent W)) eval Set.univ (fun _ => p) := by
  refine ⟨fun safe => ?_, boxes.lift_safe live⟩
  obtain ⟨_, _, _, deep⟩ := depth_of_li safe
  exact li_of_centered (boxes.centered_persistent deep)

/-- A successful reconstruction on the permanent supports transfers
unchanged. Only the target is required to have constant prices. -/
theorem Boxes.restore_constant (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ (fun _ => p))
    (good : IsLogicalInductorStream (stream R (persistent W)) eval Set.univ Q)
    (near : Approaches (stream R (persistent W)) eval (fun _ => p) Q) :
    IsLogicalInductorStream W eval Set.univ Q ∧ Approaches W eval (fun _ => p) Q :=
  restore (persistent_nonempty.mpr live) boxes.kept boxes.cube (fun _ => 0) safe good
    (by simpa only [Nat.zero_le, ite_true] using near)

/-- The original observer and decoder work verbatim with exact or noisy
accepted histories. No information about the settling dates is needed. -/
theorem Boxes.decode_constants (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    {observer : Probe ℕ R} {D : (ℕ → R) → Market ℕ R} {y : ℕ → R}
    (dec : observer.Decodes (stream R (persistent W)) eval D)
    (safe : IsLogicalInductorStream W eval Set.univ (fun _ => p))
    (accept : observer.Accepts (fun _ => p) y) :
    IsLogicalInductorStream W eval Set.univ (D y) ∧ Approaches W eval (fun _ => p) (D y) := by
  obtain ⟨good, near⟩ := dec.2 _ ((boxes.constant_iff live).mp safe) _ accept
  exact boxes.restore_constant live safe good near

namespace Program

open Nat.Partrec (Code)

variable {W : WorldStream (ℕ → ℚ)} {ask publish : Code}

/-- Preserve both programs and all their exact replies. This direction
does not require any effective presentation of the evidence. -/
theorem Succeeds.on_boxes (success : Succeeds (persistent W) ask publish)
    (boxes : Boxes W) : SucceedsOn W ask publish := by
  have base := (constants_iff.mp
    ⟨_, local_of_probe (oracle ask) (causal publish), simulated success⟩).1
  have live := persistent_nonempty.mp base
  intro p safe
  obtain ⟨y, Q, replies, quotes, good, near⟩ := success p ((boxes.constant_iff live).mp safe)
  exact ⟨y, Q, replies, quotes, boxes.restore_constant live safe good near⟩

/-- **Effective criterion for constants on changing evidence.** Only
exclusions from the persistent supports need to be enumerable. There is
no computability hypothesis about the date on which a pattern disappears. -/
theorem succeedsOn_iff (boxes : Boxes W) (enum : Exclusions (persistent W)) :
    (∃ ask publish, SucceedsOn W ask publish) ↔
      (persistent W).Nonempty ∧ EffectiveGrouping (persistent W) := by
  constructor
  · rintro ⟨ask, publish, success⟩
    have base := (boxes.constants_iff.mp
      ⟨_, local_of_probe (oracle ask) (causal publish), simulated_on success⟩).1
    exact ⟨base, success.grouping boxes base boxes.kept enum⟩
  rintro ⟨base, group⟩
  obtain ⟨ask, publish, success⟩ := (group.scan base).succeeds
  exact ⟨ask, publish, Succeeds.on_boxes success boxes⟩

end Program

end Rati.LogicalInduction.Universal.Groups
