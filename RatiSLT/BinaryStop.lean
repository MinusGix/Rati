/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryCapital

/-! # Stopping a binary bet at its first crossing

Stopping preserves fairness and inactivity. Under a fair coin a
nonnegative bet can at most double in one step. This gives a
solvent position on the opposite side of a stopped likelihood ratio.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {D : (n : ℕ) → ProbDist (Row n) ℝ}
  {p f g : Weight} {B : ℕ → Weight} {n k m : ℕ}
variable {A : ℝ} {a : Row n}

def stop (f : Weight) (A : ℝ) : Weight
  | 0, a => f 0 a
  | n + 1, a =>
    let y := stop f A n (Fin.init a)
    if A ≤ y then y else f (n + 1) a

theorem stop_follow (f : Weight) (A : ℝ) (a : Row n) (b : Bool) :
    stop f A (n + 1) (follow a b) =
      if A ≤ stop f A n a then stop f A n a else f (n + 1) (follow a b) := by
  simp only [stop, follow, Fin.init_snoc]

theorem stop_below (h : stop f A n a < A) : stop f A n a = f n a := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [stop] at h ⊢
    split
    · next hy => exact False.elim (hy.not_gt (by simpa only [hy, ite_true] using h))
    rfl

theorem Inactive.stop (h : Inactive f n a) (A : ℝ) : Inactive (stop f A) n a := by
  intro b
  rw [stop_follow]
  split
  · rfl
  next he => exact (h b).trans (stop_below (lt_of_not_ge he)).symm

theorem Capital.stopped (hf : Capital p f) (hp : Coherent p) (A : ℝ) :
    Capital p (stop f A) := by
  constructor
  · intro n a
    induction n with
    | zero => exact hf.nonneg 0 a
    | succ n ih =>
      rw [BinaryEvidence.stop]
      split
      · exact ih _
      exact hf.nonneg _ _
  intro n a
  rw [stop_follow, stop_follow]
  split
  · rw [← add_mul, hp.split]
  next h =>
    rw [stop_below (lt_of_not_ge h)]
    exact hf.fair n a

/-- Both children have half of their parent's strictly positive probability. -/
structure FairTree (p : Weight) : Prop where
  pos : ∀ n a, 0 < p n a
  half : ∀ n a b, p (n + 1) (follow a b) = p n a / 2

theorem Capital.doubling (hf : Capital p f) (hp : FairTree p) (a : Row n) (b : Bool) :
    f (n + 1) (follow a b) ≤ 2 * f n a := by
  have he := hf.fair n a
  rw [hp.half, hp.half, ← mul_add, div_mul_eq_mul_div, div_eq_iff (by norm_num),
    mul_right_comm, mul_assoc (p n a)] at he
  have hh := mul_left_cancel₀ (hp.pos n a).ne' he
  cases b <;> linarith only [hh, hf.nonneg (n + 1) (follow a true),
    hf.nonneg (n + 1) (follow a false)]

theorem Capital.stop_le (hf : Capital p f) (hp : FairTree p) (h₀ : ∀ a, f 0 a ≤ 2 * A)
    (n : ℕ) (a : Row n) : stop f A n a ≤ 2 * A := by
  induction n with
  | zero => exact h₀ a
  | succ n ih =>
    obtain ⟨⟨b, a⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective a
    change BinaryEvidence.stop f A (n + 1) (follow a b) ≤ 2 * A
    rw [stop_follow]
    split
    · exact ih a
    next he =>
      have h := lt_of_not_ge he
      rw [stop_below h] at h
      exact (hf.doubling hp a b).trans (by linarith only [h])

omit [MeasurableSpace Ω] in
theorem stop_eq {ω : Ω} (h : ∀ n, f n (history X n ω) < A) (n : ℕ) :
    stop f A n (history X n ω) = f n (history X n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history_succ, stop_follow, ih, ite_eq_right (h n).not_ge]

def hedge (f : Weight) (A : ℝ) : Weight :=
  fun n a => 1 - (stop f A n a - 1 / 2) / (2 * A)

def price (A : ℝ) := 1 - 1 / 2 / (2 * A)

theorem hedge_entry {a : Row 0} (h₀ : f 0 a = 1) (A : ℝ) : hedge f A 0 a = price A := by
  rw [hedge, stop, h₀, price]
  ring

theorem Inactive.hedge (h : Inactive f n a) (A : ℝ) : Inactive (hedge f A) n a := by
  intro b
  rw [BinaryEvidence.hedge, BinaryEvidence.hedge, h.stop A b]

theorem Capital.hedge (hf : Capital p f) (hp : Coherent p) (h : FairTree p)
    (h₀ : ∀ a, f 0 a = 1) (hA : 1 ≤ A) : Capital p (hedge f A) := by
  have hs := hf.stopped hp A
  constructor
  · intro n a
    rw [BinaryEvidence.hedge, sub_nonneg, div_le_iff₀ (by linarith only [hA])]
    linarith only [hf.stop_le h (A := A) (fun a => by rw [h₀]; linarith only [hA]) n a]
  intro n a
  simp only [BinaryEvidence.hedge, div_eq_mul_inv _ (2 * A)]
  linear_combination (1 + 1 / 2 * (2 * A)⁻¹) * hp.split n a - (2 * A)⁻¹ * hs.fair n a

theorem hedge_loss (hA : 1 ≤ A) (h : hedge f A n a < 1) : 1 / 2 < stop f A n a := by
  rw [hedge, sub_lt_self_iff, div_pos_iff_of_pos_right (by linarith only [hA]),
    sub_pos] at h
  exact h

variable {L : ℕ → ℝ}

theorem price_vanishes (hl : ∀ j, 1 ≤ L j) (hs : ¬Summable fun j => (L j)⁻¹) (k : ℕ) :
    Tendsto (fun m => ∏ j ∈ Finset.Ico k m, price (L j)) atTop (𝓝 0) := by
  let d (j : ℕ) := 1 / 2 / (2 * L j)
  have hd (j) : 0 ≤ d j := div_nonneg (by norm_num) (by linarith only [hl j])
  have hp (j) : 0 ≤ price (L j) := by
    rw [price, sub_nonneg, div_le_iff₀ (by linarith only [hl j])]
    linarith only [hl j]
  have ht : Tendsto (fun m => ∑ j ∈ Finset.range m, d j) atTop atTop := by
    apply (not_summable_iff_tendsto_nat_atTop_of_nonneg hd).mp
    have he : d = fun j => 1 / 4 * (L j)⁻¹ := by
      ext j
      unfold d
      rw [div_eq_mul_inv _ (2 * L j), mul_inv_rev]
      ring
    rwa [he, summable_mul_left_iff (by norm_num : (1 : ℝ) / 4 ≠ 0)]
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_atTop_add_const_right _ (-(∑ j ∈ Finset.range k, d j)) ht))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun m => Finset.prod_nonneg (fun j _ => hp j)) ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  change _ ≤ Real.exp (-(∑ j ∈ Finset.range m, d j + -∑ j ∈ Finset.range k, d j))
  rw [← sub_eq_add_neg, ← Finset.sum_Ico_eq_sub _ hm, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ => hp j) fun j _ => by
    rw [price, sub_eq_neg_add]
    exact Real.add_one_le_exp _

/-- Infinitely many positions either cross their boundary or keep
returning above half their initial value. No independence of the
positions or deterministic closing times is required. -/
theorem stop_recurrence (hX : ∀ m, MeasurePreserving (history X m) P (D m).toPMF.toMeasure)
    (hp : Coherent (fun j a => D j a)) (ht : FairTree (fun j a => D j a))
    (hs : Separate B) (hb : ∀ᶠ j in atTop, Capital (fun n a => D n a) (B j) ∧
      ∀ a, B j 0 a = 1)
    (hl : ∀ j, 1 ≤ L j) (hd : ¬Summable fun j => (L j)⁻¹) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, (∃ n, L j ≤ B j n (history X n ω)) ∨
      ∃ᶠ n in atTop, 1 / 2 < B j n (history X n ω) := by
  let F := fun j => hedge (B j) (L j)
  have hf : Separate F := fun i j h n a =>
    (hs i j h n a).imp (fun hi => hi.hedge _) (fun hj => hj.hedge _)
  have he := capital_recurrence (D := D) hX hp hf (fun j => price (L j))
    (hb.mono fun j hj =>
      ⟨hj.1.hedge hp ht hj.2 (hl j), fun a => hedge_entry (hj.2 a) _⟩) (price_vanishes hl hd)
  filter_upwards [he] with ω hω
  refine hω.mono fun j hj => or_iff_not_imp_left.mpr fun hn => ?_
  push Not at hn
  refine hj.mono fun n h => ?_
  exact (hedge_loss (hl j) h).trans_eq (stop_eq hn n)

end Rati.SLT.BinaryEvidence
