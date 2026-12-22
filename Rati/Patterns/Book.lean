/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Dutch books that can happen

A Dutch book is a collection of deals, each acceptable to the bettor, that together lose in every
world. From outside we may consider every deal. Inside a world only some deals can be offered and
settled. Here the deals that can happen are an arbitrary set.
-/

@[expose] public section

namespace Rati.Patterns
open Finset

variable {W O : Type*} [Fintype W]

/-- Some combination of the deals in `D`, in any positive amounts, loses in every world.
A deal is what the bettor gains in each world. -/
def Booked (D : Set (W → ℝ)) : Prop :=
  ∃ g ∈ Submodule.span NNReal D, ∀ w, g w < 0

omit [Fintype W] in
/-- Fewer possible deals make a bettor safer. -/
theorem Booked.mono {D E : Set (W → ℝ)} (h : D ⊆ E) : Booked D → Booked E :=
  fun ⟨g, hg, neg⟩ => ⟨g, Submodule.span_mono h hg, neg⟩

/-- Weights on the worlds that sum to one. -/
structure Prob (q : W → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ q w
  sum : ∑ w, q w = 1

/-- The bettor is safe exactly when some probability makes every deal *that can happen*
acceptable. The probability need not be sensible about anything else. -/
theorem safe_iff [Nonempty W] (D : Set (W → ℝ)) :
    ¬ Booked D ↔ ∃ q, Prob q ∧ ∀ g ∈ D, 0 ≤ ∑ w, q w * g w := by
  classical
  constructor
  · intro safe
    let U : Set (W → ℝ) := {g | ∀ w, g w < 0}
    let K : Set (W → ℝ) := Submodule.span NNReal D
    have openU : IsOpen U := by
      simp only [U, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun w => isOpen_lt (continuous_apply w) continuous_const
    have convU : Convex ℝ U := by
      intro x hx y hy a b ha hb ab w
      have := hx w; have := hy w
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        linarith
      · nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr ha) (hx w),
          mul_nonneg hb (neg_nonneg.mpr (hy w).le)]
    have convK : Convex ℝ K := by
      intro x hx y hy a b ha hb _
      exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨a, ha⟩ : NNReal) hx)
        (Submodule.smul_mem _ (⟨b, hb⟩ : NNReal) hy)
    have disj : Disjoint U K :=
      Set.disjoint_left.mpr fun g hU hK => safe ⟨g, hK, hU⟩
    obtain ⟨f, u, below, above⟩ := geometric_hahn_banach_open convU openU convK disj
    have u0 : u ≤ 0 := by simpa using above 0 (Submodule.zero_mem _)
    have onK : ∀ g ∈ K, 0 ≤ f g := by
      intro g hg
      by_contra neg
      push Not at neg
      have pos : 0 ≤ (u - 1) / f g := div_nonneg_of_nonpos (by linarith) neg.le
      have : u ≤ f (((u - 1) / f g) • g) :=
        above _ (Submodule.smul_mem _ (⟨(u - 1) / f g, pos⟩ : NNReal) hg)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ neg.ne] at this
      linarith
    have one : 0 < f 1 := by
      have := below (-1) fun w => by simp
      rw [map_neg] at this
      linarith
    let e : W → W → ℝ := fun w j => if w = j then 1 else 0
    have single : ∀ w, 0 ≤ f (e w) := by
      intro w
      by_contra neg
      push Not at neg
      have hc : 0 < -f (e w) / (2 * f 1) := div_pos (by linarith) (by linarith)
      have := below (-(e w) - (-f (e w) / (2 * f 1)) • 1) fun j => by
        have : 0 ≤ e w j := by simp only [e]; split_ifs <;> norm_num
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
        linarith
      rw [map_sub, map_neg, map_smul, smul_eq_mul] at this
      have half : -f (e w) / (2 * f 1) * f 1 = -f (e w) / 2 := by field_simp
      linarith
    have expand (g : W → ℝ) : f g = ∑ w, g w * f (e w) := by
      simpa [e] using LinearMap.pi_apply_eq_sum_univ f.toLinearMap g
    have total : ∑ w, f (e w) = f 1 := by simp [expand 1]
    refine ⟨fun w => f (e w) / f 1, ⟨fun w => div_nonneg (single w) one.le, ?_⟩, fun g hg => ?_⟩
    · rw [← sum_div, total, div_self one.ne']
    · have := div_nonneg (onK g (Submodule.subset_span hg)) one.le
      rw [expand g, sum_div] at this
      exact this.trans_eq (sum_congr rfl fun w _ => by ring)
  · rintro ⟨q, hq, ok⟩ ⟨g, hg, neg⟩
    have good : 0 ≤ ∑ w, q w * g w := by
      clear neg
      induction hg using Submodule.span_induction with
      | mem x hx => exact ok x hx
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
        exact add_nonneg hx hy
      | smul a x _ hx =>
        have : ∑ w, q w * (a • x) w = (a : ℝ) * ∑ w, q w * x w := by
          rw [mul_sum]
          exact sum_congr rfl fun w _ => by
            change q w * ((a : ℝ) * x w) = _
            ring
        rw [this]
        exact mul_nonneg a.2 hx
    obtain ⟨w, -, hw⟩ : ∃ w ∈ univ, 0 < q w := by
      by_contra none
      push Not at none
      have := sum_nonpos none
      rw [hq.sum] at this
      linarith
    exact absurd good (not_le.mpr (sum_neg' (fun v _ =>
      mul_nonpos_of_nonneg_of_nonpos (hq.nonneg v) (neg v).le)
      ⟨w, mem_univ w, mul_neg_of_pos_of_neg hw (neg w)⟩))

/-- Someone who names a price for each ticket in `T`, and will buy or sell at that price. -/
def quotes (T : Set (W → ℝ)) (price : (W → ℝ) → ℝ) : Set (W → ℝ) :=
  {g | ∃ t ∈ T, (g = fun w => t w - price t) ∨ g = fun w => price t - t w}

/-- Prices are safe exactly when some probability gives them for every ticket that can be
settled. A mistaken price for any other ticket costs nothing. -/
theorem prices_safe_iff [Nonempty W] (T : Set (W → ℝ)) (price : (W → ℝ) → ℝ) :
    ¬ Booked (quotes T price) ↔ ∃ q, Prob q ∧ ∀ t ∈ T, price t = ∑ w, q w * t w := by
  rw [safe_iff]
  refine exists_congr fun q => and_congr_right fun hq => ?_
  have buy (t : W → ℝ) : ∑ w, q w * (t w - price t) = ∑ w, q w * t w - price t := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq.sum, one_mul]
  have sell (t : W → ℝ) : ∑ w, q w * (price t - t w) = price t - ∑ w, q w * t w := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq.sum, one_mul]
  constructor
  · intro h t ht
    have a := h _ ⟨t, ht, Or.inl rfl⟩
    have b := h _ ⟨t, ht, Or.inr rfl⟩
    rw [buy] at a
    rw [sell] at b
    linarith
  · rintro h g ⟨t, ht, rfl | rfl⟩
    · rw [buy, h t ht, sub_self]
    · rw [sell, h t ht, sub_self]

/-- Tickets that can be settled by someone who only sees `view`. -/
def settled (view : W → O) : Set (W → ℝ) := {t | ∃ g : O → ℝ, t = g ∘ view}

/-- Betting with such a person can fix how likely each thing they may see is, and nothing more. -/
theorem same_prices_iff_same_view [Finite O] [DecidableEq O] (view : W → O) (q r : W → ℝ) :
    (∀ t ∈ settled view, ∑ w, q w * t w = ∑ w, r w * t w) ↔
      ∀ o, (∑ w, if view w = o then q w else 0) = ∑ w, if view w = o then r w else 0 := by
  have := Fintype.ofFinite O
  constructor
  · intro h o
    simpa using h _ ⟨fun x => if x = o then 1 else 0, rfl⟩
  · rintro h _ ⟨g, rfl⟩
    have split (q : W → ℝ) : ∑ w, q w * (g ∘ view) w =
        ∑ o, g o * ∑ w, if view w = o then q w else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => by simp [mul_comm]
    rw [split, split]
    exact sum_congr rfl fun o _ => by rw [h o]

/-! ## Sleeping Beauty, seen by a bookmaker

`true` is heads. Each waking buys a ticket on heads at price `p`. Heads honors one ticket and
tails honors `k`. -/

/-- What is gained from buying at each waking. -/
def waking (k p : ℝ) : Bool → ℝ := fun heads => if heads then 1 - p else -(k * p)

/-- What is gained from buying a ticket on heads for 1/2 before the coin is tossed. -/
noncomputable def sunday : Bool → ℝ := fun heads => if heads then 1/2 else -(1/2)

/-- If only the wakings bet, no price from 0 to 1 can be exploited. -/
theorem wakings_alone {k : ℝ} (hk : 0 < k) (p : ℝ) :
    ¬ Booked {waking k p, -waking k p} ↔ 0 ≤ p ∧ p ≤ 1 := by
  rw [safe_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Fintype.sum_bool, waking, Pi.neg_apply]
  constructor
  · rintro ⟨q, hq, a, b⟩
    have s := hq.sum
    rw [Fintype.sum_bool] at s
    have h := hq.nonneg true
    have t := hq.nonneg false
    simp only [ite_true, Bool.false_eq_true, ite_false] at a b
    constructor <;> by_contra bad <;> push Not at bad
    · nlinarith [mul_nonneg h (neg_nonneg.mpr bad.le), mul_nonneg (mul_nonneg t hk.le)
        (neg_nonneg.mpr bad.le), mul_pos hk (neg_pos.mpr bad)]
    · have kp : 0 < k * p := mul_pos hk (by linarith)
      have x := mul_nonneg h (sub_nonneg.mpr bad.le)
      have y := mul_nonneg t kp.le
      have x0 : q true * (p - 1) = 0 := by linarith
      have y0 : q false * (k * p) = 0 := by linarith
      rcases mul_eq_zero.mp x0 with x0 | x0 <;> rcases mul_eq_zero.mp y0 with y0 | y0 <;>
        linarith
  · rintro ⟨h0, h1⟩
    have pos : 0 < 1 - p + k * p := by
      rcases h0.eq_or_lt with rfl | h
      · norm_num
      · have := mul_pos hk h; linarith
    refine ⟨fun h => if h then k * p / (1 - p + k * p) else (1 - p) / (1 - p + k * p),
      ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro (_ | _)
      · simpa using div_nonneg (sub_nonneg.mpr h1) pos.le
      · simpa using div_nonneg (mul_nonneg hk.le h0) pos.le
    · rw [Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]; field_simp; ring
    all_goals
      simp only [ite_true, Bool.false_eq_true, ite_false]
      apply le_of_eq
      field_simp
      ring

/-- If the bookmaker can also deal before the toss, exactly one price is safe. It is 1/3 when
every waking is paid (`k = 2`) and 1/2 when one ticket is honored in each world (`k = 1`). -/
theorem wakings_and_sunday {k : ℝ} (hk : 0 < k) (p : ℝ) :
    ¬ Booked {waking k p, -waking k p, sunday, -sunday} ↔ p = 1 / (1 + k) := by
  have nz : 1 + k ≠ 0 := by positivity
  rw [safe_iff, eq_div_iff nz]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Fintype.sum_bool, waking, sunday, Pi.neg_apply, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨q, hq, a, b, c, d⟩
    have s := hq.sum
    rw [Fintype.sum_bool] at s
    have h : q true = 1/2 := by linarith
    have t : q false = 1/2 := by linarith
    rw [h, t] at a b
    linarith
  · intro h
    exact ⟨fun _ => 1/2, ⟨fun _ => by norm_num, by norm_num⟩, by linarith, by linarith,
      by norm_num, by norm_num⟩

end Rati.Patterns
