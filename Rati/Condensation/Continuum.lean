/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Continuum split decisions

The sparse recurrence, its block statistic, and estimates for the phase
boundaries in docs/PARITY_CONTINUUM.md. The probabilistic reduction from a
Poisson routing rule to these hypotheses is separate.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Continuum
open Real

/-- A nonempty configuration splits exactly when it is the disjoint union
of two nonempty configurations that are themselves kept whole. -/
def ClosedSplits {ι : Type} [DecidableEq ι] (S : Finset ι → Prop) : Prop :=
  ∀ d, S d ↔ ∃ a b, a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧
    a ∪ b = d ∧ ¬ S a ∧ ¬ S b

/-- No permutation symmetry of the split relation is assumed. -/
theorem split_iff_even {ι : Type} [DecidableEq ι] {S : Finset ι → Prop}
    (h : ClosedSplits S) (d : Finset ι) :
    S d ↔ 0 < d.card ∧ d.card % 2 = 0 := by
  induction d using Finset.strongInductionOn with
  | _ d ih =>
    rw [h]
    constructor
    · rintro ⟨a, b, ha, hb, dis, rfl, na, nb⟩
      have ca := Finset.card_pos.mpr ha
      have cb := Finset.card_pos.mpr hb
      have sum := Finset.card_union_of_disjoint dis
      have sa : a ⊂ a ∪ b :=
        ⟨Finset.subset_union_left, fun le => by have := Finset.card_le_card le; omega⟩
      have sb : b ⊂ a ∪ b :=
        ⟨Finset.subset_union_right, fun le => by have := Finset.card_le_card le; omega⟩
      rw [ih a sa] at na
      rw [ih b sb] at nb
      omega
    · rintro ⟨pos, ev⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp pos
      have ce := Finset.card_erase_of_mem hi
      have c1 : ({i} : Finset ι).card = 1 := Finset.card_singleton _
      have s1 : ({i} : Finset ι) ⊂ d :=
        ⟨Finset.singleton_subset_iff.mpr hi, fun le => by have := Finset.card_le_card le; omega⟩
      refine ⟨{i}, d.erase i, Finset.singleton_nonempty _, Finset.card_pos.mp (by omega),
        by simp, by simp [hi], ?_, ?_⟩
      · rw [ih _ s1]
        omega
      · rw [ih _ (Finset.erase_ssubset hi)]
        omega

inductive CountClass
  | empty
  | odd
  | positiveEven
  deriving DecidableEq

def classify (n : ℕ) : CountClass :=
  if n = 0 then .empty else if n % 2 = 1 then .odd else .positiveEven

def merge : CountClass → CountClass → CountClass
  | .empty, y => y
  | x, .empty => x
  | .odd, .odd | .positiveEven, .positiveEven => .positiveEven
  | _, _ => .odd

theorem classify_add (n m : ℕ) :
    classify (n + m) = merge (classify n) (classify m) := by
  unfold classify
  split_ifs <;> first | rfl | omega

/-- A normalized block calculation needs only one of these three values. -/
theorem merge_assoc (a b c : CountClass) : merge (merge a b) c = merge a (merge b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The scalar bound used for the price of vanishingly rare splits.
Integrate the tangent of log at the midpoint of [1,1+x]. -/
theorem midpoint {x : ℝ} (hx : 0 ≤ x) :
    (1+x) * log (1+x) ≤ x * (1 + log (1+x/2)) := by
  let m := 1+x/2
  have hm : 0 < m := by unfold m; positivity
  have l : (1:ℝ) ≤ 1+x := by linarith
  have a : ContinuousOn log (Set.Icc 1 (1+x)) :=
    continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  have b : Continuous (fun t : ℝ => t / m + (log m - 1)) := by fun_prop
  have le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l
    (a.intervalIntegrable_of_Icc l) (b.intervalIntegrable _ _)
    (fun t ht => by
      have pt := lt_of_lt_of_le zero_lt_one ht.1
      have v := log_le_sub_one_of_pos (div_pos pt hm)
      rw [log_div pt.ne' hm.ne'] at v
      linarith)
  rw [integral_log, log_one, intervalIntegral.integral_add
    ((continuous_id'.div_const m).intervalIntegrable _ _)
    (intervalIntegrable_const), intervalIntegral.integral_div,
    integral_id, intervalIntegral.integral_const, smul_eq_mul] at le
  have eq : ((1+x)^2-1^2)/2/m = x := by field_simp; unfold m; ring
  rw [eq] at le
  unfold m at le
  linarith

/-- The maximum ratio in the large-intensity estimate occurs at an
endpoint of the interval for the balanced split mass. -/
theorem dense_bound {s b : ℝ} (hb : 0 ≤ b) (le : b ≤ s) (hs : s ≤ 1)
    (pos : 0 < s) :
    b * log (2*b) + (1-b) * log (1-b) ≤
      b / s * (s * log (2*s) + (1-s) * log (1-s)) := by
  have ls := div_nonneg hb pos.le
  have rs := sub_nonneg.mpr ((div_le_one pos).mpr le)
  have h := convexOn_mul_log.2 (show (1-s) ∈ Set.Ici (0:ℝ) from sub_nonneg.mpr hs)
    (show (1:ℝ) ∈ Set.Ici (0:ℝ) by simp) ls rs (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one] at h
  rw [show b / s * (1 - s) + (1 - b / s) = 1-b by field_simp; ring] at h
  rcases hb.eq_or_lt with h0 | h0
  · simp [← h0]
  have h' := mul_le_mul_of_nonneg_left
    (log_le_log (show 0 < 2*b by positivity) (by linarith : 2*b ≤ 2*s)) hb
  rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ pos.ne']
  exact add_le_add h' h

/-- A split into two odd parts cannot preserve a single fixed coloring
on all pairs in any triple. -/
theorem pair_obstruction (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> simp

/-- The state of a Poisson block is determined by its empty mass and
the mean of (-1)^N. Both coordinates multiply on independent pooling. -/
def state (θ : ℝ) : ℝ × ℝ := (exp (-θ), exp (-2*θ))

theorem pool (θ η : ℝ) : state (θ + η) = state θ * state η := by
  unfold state
  rw [show -(θ+η) = -θ + -η by ring, mul_add, exp_add, exp_add]
  rfl

theorem split_mass (θ : ℝ) :
    (1 + (state θ).2)/2 - (state θ).1 = (1-exp (-θ))^2/2 := by
  simp only [state, show (-2:ℝ)*θ = -θ + -θ by ring, exp_add]
  ring

/-- At the same total intensity, b equal independent blocks recover the
same parity statistics. -/
theorem block_fixed (θ : ℝ) {b : ℕ} (hb : 0 < b) :
    state (θ/b) ^ b = state θ := by
  have hn : (b : ℝ) ≠ 0 := by positivity
  have eq (n : ℕ) : state (θ/b) ^ n = state (n * (θ/b)) := by
    induction n with
    | zero =>
      simp only [state, pow_zero, Nat.cast_zero, zero_mul, neg_zero, mul_zero, exp_zero]
      rfl
    | succ n ih => rw [pow_succ, ih, ← pool, Nat.cast_succ, add_mul, one_mul]
  rw [eq, mul_div_cancel₀ _ hn]

/-- Endpoint price per incoming unit, with the removable value at zero. -/
def charge (x : ℝ) := if x = 0 then 1 else (1+x)*log (1+x)/x

theorem charge_le {x : ℝ} (hx : 0 ≤ x) : charge x ≤ 1 + log (1+x/2) := by
  rcases hx.eq_or_lt with e | e
  · simp [← e, charge]
  rw [charge, ite_eq_right e.ne', div_le_iff₀ e, mul_comm _ x]
  exact midpoint hx

/-- Only one endpoint can need the full cap when the product is small. -/
theorem pair_charge {x y T : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lx : x ≤ T) (ly : y ≤ T) :
    charge x + charge y ≤ 2 + log (1+T/2) + √(x*y)/2 := by
  have aux {u v : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (uv : u ≤ v) (vt : v ≤ T) :
      charge u + charge v ≤ 2 + log (1+T/2) + √(u*v)/2 := by
    have r := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left uv u0)
    rw [Real.sqrt_mul_self u0] at r
    linarith [charge_le u0, charge_le v0,
      log_le_sub_one_of_pos (show 0 < 1+u/2 by positivity),
      log_le_log (show 0 < 1+v/2 by positivity) (show 1+v/2 ≤ 1+T/2 by linarith)]
  rcases le_total x y with h | h
  · exact aux hx hy h ly
  · rw [add_comm (charge x), mul_comm x]
    exact aux hy hx h lx

end Rati.Condensation.Continuum
