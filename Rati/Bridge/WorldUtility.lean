/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Physics.Experiment
import Rati.Learning.Channel
import Mathlib.Tactic.Linarith

/-!
# World scores, observed records and partial evaluation

An experiment records what the agent can observe. A score on interventions and
contexts can refer to facts outside that record. We compare exact representation,
preservation of payoff differences, and agreement between possible completions.
See `docs/WORLD_UTILITY.md` for the interpretation and its limits.
-/

namespace Rati.Bridge.WorldUtility

open Rati.Physics Rati.Learning

variable {A E O W R : Type} [Field R]

section Records

/-- Preserving every payoff difference allows an extra term depending on the
context, even when no function of the observed record can recover that term. -/
theorem gaps_iff_offset (X : Experiment A E O) (u : A → E → R) (v : O → R) (ref : A) :
    (∀ a b e, u a e - u b e = v (X.run a e) - v (X.run b e)) ↔
      ∃ c : E → R, ∀ a e, u a e = v (X.run a e) + c e := by
  constructor
  · intro h
    refine ⟨fun e => u ref e - v (X.run ref e), fun a e => ?_⟩
    rw [← sub_eq_iff_eq_add', sub_eq_sub_iff_sub_eq_sub]
    exact h a ref e
  · rintro ⟨c, hc⟩ a b e
    rw [hc, hc, add_sub_add_right_eq_sub]

/-- When interventions share one distribution on contexts, an additive
context term cancels under each prior separately. -/
theorem offset_cancels [Fintype E] [LinearOrder R] (μ : ProbDist E R)
    (f g c : E → R) :
    μ.expect (fun e => f e + c e) - μ.expect (fun e => g e + c e) =
      μ.expect f - μ.expect g := by
  rw [μ.expect_add, μ.expect_add, add_sub_add_right_eq_sub]

/-- Even a complete record of the chosen action need not reveal its remote effect. -/
def receipt : Experiment Bool Bool Bool := ⟨fun a _ => a⟩

/-- Spending one unit delivers two units of help only in the connected context. -/
def help (send connected : Bool) : ℚ :=
  if send then (if connected then 2 else 0) - 1 else 0

/-- No adaptive experiment on these receipts distinguishes the contexts.
The world score nevertheless gives opposite strict rankings. -/
theorem receipt_separation :
    (∀ t : Experiment.Test Bool Bool Bool,
      receipt.conduct true t = receipt.conduct false t) ∧
    help false true < help true true ∧ help true false < help false false ∧
    ¬ ∃ v : Bool → ℚ, ∀ a b e,
      help a e - help b e = v (receipt.run a e) - v (receipt.run b e) := by
  refine ⟨fun t => receipt.conduct_eq (e := true) (e' := false) rfl t,
    by norm_num [help], by norm_num [help], ?_⟩
  rintro ⟨v, h⟩
  have he : help true true - help false true = help true false - help false false :=
    (h true false true).trans (h true false false).symm
  norm_num [help] at he

/-- Under a specified prior the same physical decision can have positive value
without any feedback from the recipient. -/
theorem send_iff (μ : ProbDist Bool ℚ) :
    μ.expect (help false) < μ.expect (help true) ↔ 1 / 2 < μ true := by
  have h := μ.sum_eq_one
  rw [Fintype.sum_bool] at h
  norm_num [ProbDist.expect, Fintype.sum_bool, help]
  rw [div_lt_iff₀ (by norm_num), ← h, mul_two, add_lt_add_iff_left]

/-- A shared cap couples local help and a remote contribution that the action
cannot change. Without the cap, helping gains one in either context. -/
theorem shared_cap_reverses_help :
    let benefit := fun (localHelp remote : ℚ) => min 2 (localHelp + remote) - localHelp / 2
    (∀ remote : ℚ, (2 + remote - 1) - remote = 1) ∧
      benefit 0 0 < benefit 2 0 ∧ benefit 2 2 < benefit 0 2 := by
  norm_num
  intro remote
  ring

/-- The safe option gives 1 in both contexts and the risky option gives 0 or 3.
Adding a common -4 in the second context reverses the maximin comparison. -/
theorem maximin_offset_reversal :
    min (0 : ℚ) 3 < min 1 1 ∧ min (1 : ℚ) (1 - 4) < min 0 (3 - 4) := by
  norm_num

end Records

section Partial

/-- An observation score can agree with all defined world judgments exactly
when no two such judgments conflict on a common record. The score assigned to
a record with no judgment is arbitrary. -/
theorem partial_record_iff (see : W → O) (u : W → Option R) :
    (∃ v : O → R, ∀ w r, u w = some r → v (see w) = r) ↔
    ∀ w z x y, see w = see z → u w = some x → u z = some y → x = y := by
  constructor
  · rintro ⟨v, h⟩ w z x y hs hx hy
    exact (h w x hx).symm.trans ((congrArg v hs).trans (h z y hy))
  · intro h
    classical
    have existsAt (o : O) : ∃ x, ∀ w r, see w = o → u w = some r → x = r := by
      by_cases hw : ∃ w x, see w = o ∧ u w = some x
      · obtain ⟨w, x, he, hx⟩ := hw
        exact ⟨x, fun z y hz hy => h w z x y (he.trans hz.symm) hx hy⟩
      · exact ⟨0, fun w x he hx => (hw ⟨w, x, he, hx⟩).elim⟩
    choose v hv using existsAt
    exact ⟨v, fun w r hw => hv (see w) w r rfl hw⟩

variable [LinearOrder R] [Fintype W]

/-- Unknown entries receive values from one completion shared across both plans. -/
def complete (u : W → Option R) (fill : W → R) (w : W) : R :=
  (u w).getD (fill w)

/-- Expected advantage of the first plan under a common evaluation of worlds. -/
def gap (p q : ProbDist W R) (u : W → Option R) (fill : W → R) : R :=
  p.expect (complete u fill) - q.expect (complete u fill)

theorem gap_eq_sum (p q : ProbDist W R) (u : W → Option R) (fill : W → R) :
    gap p q u fill = ∑ w, (p w - q w) * complete u fill w := by
  simp only [gap, ProbDist.expect, sub_mul, Finset.sum_sub_distrib]

/-- If probability changes at a single unresolved world, unrestricted completions
can give the comparison any value at all. The other entries stay fixed. -/
theorem arbitrary_gap_of_unknown (p q : ProbDist W R) (u : W → Option R)
    (w : W) (hu : u w = none) (hne : p w ≠ q w) (fill : W → R) (t : R) :
    ∃ g : W → R, (∀ z, z ≠ w → g z = fill z) ∧ gap p q u g = t := by
  classical
  let d := (t - gap p q u fill) / (p w - q w)
  let g := fun z => if z = w then fill z + d else fill z
  refine ⟨g, fun z hz => ite_eq_right hz, ?_⟩
  have hdiff : gap p q u g - gap p q u fill = (p w - q w) * d := by
    rw [gap_eq_sum, gap_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single w]
    · simp [complete, hu, g, mul_add]
    · intro z _ hz
      simp [complete, g, hz]
    · simp
  unfold d at hdiff
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hne)] at hdiff
  exact sub_left_injective hdiff

/-- Exact criterion for comparing two plans without resolving every concept.
This allows arbitrary independent real or rational values for the unknown entries. -/
theorem gap_independent_iff (p q : ProbDist W R) (u : W → Option R) :
    (∀ f g, gap p q u f = gap p q u g) ↔ ∀ w, u w = none → p w = q w := by
  constructor
  · intro h w hw
    by_contra hne
    let f := fun _ : W => (0 : R)
    obtain ⟨g, _, hg⟩ := arbitrary_gap_of_unknown p q u w hw hne f (gap p q u f + 1)
    have contra := (h f g).trans hg
    exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using contra.symm)
  · intro h f g
    rw [gap_eq_sum, gap_eq_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases hw : u w with
    | none => rw [h w hw, sub_self, zero_mul, zero_mul]
    | some x => simp [complete, hw]

/-- For independently bounded unknown entries, the worst completion of a
comparison uses the lower bound where p puts more mass, the upper bound
where q puts more mass. It is the same utility for both plans. -/
def adverseFill (p q : ProbDist W R) (lo hi : W → R) (w : W) : R :=
  if q w ≤ p w then lo w else hi w

theorem adverseFill_minimizes [IsStrictOrderedRing R] (p q : ProbDist W R)
    (u : W → Option R) (lo hi : W → R) (hn : ∀ w, lo w ≤ hi w) :
    (∀ w, lo w ≤ adverseFill p q lo hi w ∧ adverseFill p q lo hi w ≤ hi w) ∧
    ∀ f, (∀ w, u w = none → lo w ≤ f w ∧ f w ≤ hi w) →
      gap p q u (adverseFill p q lo hi) ≤ gap p q u f := by
  constructor
  · intro w
    unfold adverseFill
    split <;> simp [hn w]
  intro f hf
  rw [gap_eq_sum, gap_eq_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  cases hw : u w with
  | some x => simp [complete, hw]
  | none =>
    simp only [complete, hw, Option.getD_none, adverseFill]
    split
    · exact mul_le_mul_of_nonneg_left (hf w hw).1 (sub_nonneg.mpr ‹_›)
    · exact mul_le_mul_of_nonpos_left (hf w hw).2 (sub_nonpos.mpr (le_of_not_ge ‹_›))

/-- One shared unresolved weight on a feature of histories. The plans can
have disjoint support and still agree on the feature's expectation. -/
def weightedGap (p q : ProbDist W R) (known feature : W → R) (t : R) : R :=
  p.expect (fun w => known w + t * feature w) -
    q.expect (fun w => known w + t * feature w)

theorem weightedGap_eq (p q : ProbDist W R) (known feature : W → R) (t : R) :
    weightedGap p q known feature t = p.expect known - q.expect known +
      t * (p.expect feature - q.expect feature) := by
  unfold weightedGap
  rw [p.expect_add, q.expect_add, p.expect_const_mul, q.expect_const_mul]
  ring

/-- For an additive feature with a shared coefficient, agreement on the
expected feature is necessary and sufficient for an invariant payoff gap. -/
theorem weightedGap_independent_iff (p q : ProbDist W R) (known feature : W → R) :
    (∀ s t, weightedGap p q known feature s = weightedGap p q known feature t) ↔
      p.expect feature = q.expect feature := by
  constructor
  · intro h
    have he := h 1 0
    rw [weightedGap_eq, weightedGap_eq, one_mul, zero_mul, add_zero] at he
    exact sub_eq_zero.mp (add_eq_left.mp he)
  · intro h s t
    rw [weightedGap_eq, weightedGap_eq, h, sub_self, mul_zero, mul_zero]

end Partial

end Rati.Bridge.WorldUtility
