/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchTarget

/-!
# How long does it take to observe a training label?

An estimate dated `i` is evaluated against the midpoint after `a i`
further bits. For this to give a necessary and sufficient supervised
loss for safety, the residual widths `4 ^ (-a i)` must have bounded
total. No monotonicity or uniform convergence rate is assumed.
-/

namespace Rati.LogicalInduction.Branching.Preview

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {P : Market Unit R} {M : Rule (Unit → R)} {x : Path} {a : ℕ → ℕ} {i j : ℕ}

/-- Access to the first `i + a i` bits at day `i`. In particular, taking
`a` identically zero gives ordinary online access. -/
def Sees (a : ℕ → ℕ) (M : Rule (Unit → R)) : Prop :=
  ∀ x y i, Same x y (i + a i) → M x i = M y i

/-- A reference label observable after the given delay. Supervising a
policy does not give it access to the label at prediction time. -/
def label (R : Type*) [Field R] (a : ℕ → ℕ) : Rule (Unit → R) :=
  fun x i => payoff (center R x (i + a i))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem label_sees (R : Type*) [Field R] (a : ℕ → ℕ) : Sees a (label R a) :=
  fun x y i h => congrArg payoff (center_online R x y (i + a i) h)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem factor (R : Type*) [Field R] (i j : ℕ) :
    radius R (i+j) = (1/4:R)^j * radius R i := by
  unfold radius
  rw [pow_add]
  ring

theorem shorter (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (le : i < j) :
    (1/4:R)^j ≤ (1/2:R)^(i+1) :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) le).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

/-- Relative error between two reference labels. -/
theorem loss_bound (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Path) (a : ℕ → ℕ) (i : ℕ) :
    relative (target R x) (label R a x) i ≤ (1 / 4 : R) ^ (a i) + (1/2:R)^(i+1) := by
  let t := i + (i+1)
  let u := i + a i
  have dist : |center R x t - center R x u| ≤ radius R u + radius R t := by
    rcases le_total u t with le | le
    · have h : |center R x t - center R x u| ≤ radius R u :=
        (stream R x).anti le (possible R x _)
      exact h.trans (le_add_of_nonneg_right (radius_pos R _).le)
    rw [abs_sub_comm]
    have h : |center R x u - center R x t| ≤ radius R t :=
      (stream R x).anti le (possible R x _)
    exact h.trans (le_add_of_nonneg_left (radius_pos R _).le)
  have pos := radius_pos R i
  rw [relative, div_le_iff₀ (by positivity)]
  refine dist.trans ?_
  unfold u t
  rw [factor, factor]
  have le := mul_le_mul_of_nonneg_right (shorter R (show i < i+1 by omega)) pos.le
  have nn : 0 ≤ (1/4 : R)^(a i) * radius R i := by positivity
  have nn' : 0 ≤ (1/2 : R)^(i+1) * radius R i := by positivity
  linarith

/-- A wrong half-interval at the maturity date costs a fixed fraction
of the remaining width. The last term pays for labels arriving even
later than the usual target. Equality with the midpoint counts on both
sides. -/
theorem charge (a : ℕ → ℕ) (x : Path) (i : ℕ)
    (wrong : if x (i + a i) then P i () ≤ center R x (i + a i)
      else center R x (i + a i) ≤ P i ()) :
    (1/4 : R)^(a i) ≤ 8 * relative (target R x) P i + (1/2:R)^(i+1) := by
  rcases lt_or_ge i (a i) with later | now
  · exact (shorter R later).trans (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (relative_nn ..)))
  have here := side (show i + a i < i + (i+1) by omega)
    (possible R x (i+(i+1)))
  have far : radius R (i+a i) / 4 ≤ |target R x i () - P i ()| := by
    unfold target payoff
    split at here
    · rw [ite_eq_left ‹_›] at wrong
      exact le_trans (by linarith) (le_abs_self _)
    · rw [ite_eq_right ‹_›] at wrong
      exact le_trans (by linarith) (neg_le_abs _)
  rw [factor] at far
  apply le_add_of_le_of_nonneg _ (by positivity)
  have pos := radius_pos R i
  rw [relative, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- The extra geometric term has bounded total over the quote field,
even when incomplete. -/
theorem add_halves {e : ℕ → R} {c : R} (h : FiniteCost e) (nn : 0 ≤ c) :
    FiniteCost (fun i => c * e i + (1/2:R)^(i+1)) := by
  obtain ⟨B, cap⟩ := h.2
  refine ⟨fun i => add_nonneg (mul_nonneg nn (h.1 _)) (by positivity), c * B + 1, fun n => ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_left (cap n) nn)
  cases n with
  | zero => simp
  | succ n => rw [Rati.Math.sum_half_pow_succ]; exact sub_le_self _ (by positivity)

theorem error_budget [Archimedean R]
    (safe : IsLogicalInductorStream (stream R x) payoff Set.univ P) :
    FiniteCost (fun i => 8 * relative (target R x) P i + (1/2:R)^(i+1)) :=
  add_halves ((target_iff x P).mp safe) (by norm_num)

/-- **Exact cost of delayed midpoint labels**, on every individual path. -/
theorem label_iff [Archimedean R] (x : Path) (a : ℕ → ℕ) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (label R a x) ↔
      FiniteCost (fun i => (1 / 4 : R) ^ (a i)) := by
  constructor
  · intro safe
    refine (error_budget safe).of_eventually_le (fun i => by positivity)
      ⟨0, fun i _ => charge a x i ?_⟩
    split <;> exact le_rfl
  intro cost
  rw [target_iff]
  refine (add_halves cost (c := 1) zero_le_one).of_eventually_le
    (relative_nn _ _) ⟨0, fun i _ => ?_⟩
  rw [one_mul]
  exact loss_bound R x a i

/-- With a valid delay schedule the exact criterion can use the
observed labels instead of the later reference price. -/
theorem loss_iff [Archimedean R] (x : Path) (P : Market Unit R)
    (cost : FiniteCost (fun i => (1 / 4 : R) ^ (a i))) :
    IsLogicalInductorStream (stream R x) payoff Set.univ P ↔
      FiniteCost (relative (label R a x) P) :=
  safe_iff_relative ((label_iff x a).mpr cost) P

end Rati.LogicalInduction.Branching.Preview
