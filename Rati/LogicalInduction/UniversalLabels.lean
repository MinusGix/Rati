/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalAlignment
import Rati.LogicalInduction.UniversalFloors

/-!
# Asynchronous scalar labels with no trusted market

The labels need only be accurate in ordinary absolute units in the
limit on each claim. They may be inconsistent across claims, need not
have bounded variation, and may fail every capital guarantee. A learner
with finite overnight movement only has to revisit each scalar label
to arbitrary accuracy arbitrarily late. Persistence and the local
ceiling condition on the evidence complete the safety criterion.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {T : Market Φ R}

/-- Pointwise accuracy against all currently possible worlds. -/
def Labels (W : WorldStream World) (eval : World → Φ → R) (T : Market Φ R) : Prop :=
  ∀ (x : Φ) (ε : R), 0 < ε → ∃ m, ∀ i ≥ m, ∀ w ∈ W.atDay i, |T i x - eval w x| ≤ ε

theorem Labels.resolves (label : Labels W eval T) : Resolves W eval := by
  apply Resolves.of_claims
  intro x ε pos
  obtain ⟨m, near⟩ := label x _ (half_pos pos)
  refine ⟨m, fun w hw v hv => (abs_sub_le _ (T m x) _).trans ?_⟩
  rw [abs_sub_comm (eval w x)]
  simpa only [add_halves] using add_le_add (near m le_rfl w hw) (near m le_rfl v hv)

/-- Selecting a possibly different plausible world for each claim
each day is sufficient when the payoffs settle claim by claim. -/
theorem Resolves.labels (settle : Resolves W eval)
    (bounded : ∀ x, ∃ m, ∃ b : R, ∀ w ∈ W.atDay m, |eval w x| ≤ b)
    (possible : ∀ i x, ∃ v ∈ W.atDay i, T i x = eval v x) : Labels W eval T := by
  intro x ε pos
  obtain ⟨m, small⟩ := (resolves_iff_claims bounded).mp settle x ε pos
  refine ⟨m, fun i hi w hw => ?_⟩
  obtain ⟨v, hv, eq⟩ := possible i x
  rw [eq]
  exact small v (W.anti hi hv) w (W.anti hi hw)

/-- Eventual accuracy on each claim pays every old floor. The proof
uses one finite support at a time. -/
theorem Labels.checks (label : Labels W eval P) (live : ∀ n, (W.atDay n).Nonempty) :
    ChecksFloors W eval P := by
  choose w hw using live
  intro i q b low ε pos
  have claims (x : Φ) (a : R) (ha : 0 < a) :
      ∃ m, ∀ n ≥ m, |P n x - eval (w n) x| ≤ a := by
    obtain ⟨m, near⟩ := label x a ha
    exact ⟨m, fun n hn => near n hn (w n) (hw n)⟩
  obtain ⟨m, later⟩ := portfolio_of_claims (P := P) (Q := fun n => eval (w n)) claims q ε pos
  refine ⟨max m i, le_max_right .., ?_⟩
  linarith [(abs_le.mp (later _ (le_max_left m i))).1,
    low _ (W.anti (le_max_right m i) (hw _))]

/-- A feasible quote agrees with such labels eventually, even on dates
where the labels themselves contradict a portfolio identity. -/
theorem Labels.visited (label : Labels W eval T) (live : ∀ n, (W.atDay n).Nonempty)
    (ok : Feasible W eval P) : Revisits P T := by
  intro x ε pos m
  obtain ⟨a, good⟩ := ok
  obtain ⟨b, near⟩ := label x ε pos
  let n := max m (max a b)
  have an : a ≤ n := by unfold n; omega
  have bn : b ≤ n := by unfold n; omega
  have lo := good n an (Finsupp.single x 1) (T n x - ε) (fun v hv => by
    rw [value_single, one_mul]
    linarith [(abs_le.mp (near n bn v hv)).2]) (live _)
  have hi := good n an (Finsupp.single x (-1)) (-(T n x + ε)) (fun v hv => by
    rw [value_single, neg_one_mul]
    linarith [(abs_le.mp (near n bn v hv)).1]) (live _)
  simp only [value_single, one_mul, neg_one_mul] at lo hi
  exact ⟨n, le_max_left .., abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- A single late comparison per claim and tolerance propagates back
to earlier quotes as soon as remaining variation is at most one.
The labels have no variation restriction. -/
theorem Labels.learn (label : Labels W eval T) (live : ∀ n, (W.atDay n).Nonempty)
    (visit : Revisits P T) (lim : VariationAt W eval P m 1) : Labels W eval P := by
  intro x ε pos
  have hp : 0 < ε/6 := by positivity
  obtain ⟨a, near⟩ := label x _ hp
  refine ⟨max m a, fun i hi w hw => ?_⟩
  have ai := (le_max_right ..).trans hi
  have width : Spread (W.atDay i) eval (Finsupp.single x 1) (ε/3) := by
    intro u hu v hv
    rw [value_single, value_single, one_mul, one_mul]
    linarith [(abs_le.mp (near i ai u hu)).1, (abs_le.mp (near i ai v hv)).2]
  obtain ⟨j, ij, cmp⟩ := visit x _ hp i
  have step := (lim.later ((le_max_left ..).trans hi)).distance ij (live j)
    (by positivity) width
  simp only [value_single, one_mul, mul_one] at step
  obtain ⟨v, hv⟩ := live j
  have earlier := near i ai v (W.anti ij hv)
  have later := near j (ai.trans ij) v hv
  have now := near i ai w hw
  rw [abs_le] at cmp step earlier later now ⊢
  constructor <;> linarith

/-- Safety from weak scalar feedback. Even a single label provider
suffices, and it need not have a safe pricing strategy. -/
theorem Labels.safe_iff [Archimedean R] (label : Labels W eval T)
    (live : ∀ n, (W.atDay n).Nonempty) :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Persists W eval ∧
        Revisits P T ∧ FiniteVariation W eval P := by
  constructor
  · intro safe
    obtain ⟨cap, keep, ok, var⟩ := label.resolves.safe_iff.mp safe
    exact ⟨cap, keep, label.visited live ok, var⟩
  rintro ⟨cap, keep, visit, var⟩
  obtain ⟨_, _, lim⟩ := var.small 0 zero_lt_one
  exact (label.resolves.floors_iff live).mpr
    ⟨cap, keep, (label.learn live visit lim).checks live, var⟩

end Rati.LogicalInduction.Universal
