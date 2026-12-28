/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryStop

/-! # Keeping a potential positive on infinitely many blocks

A nonnegative function with conditional mean at least its current
value can finance a smaller fair bet. Once the potential vanishes,
the bet stays at zero even if the potential recovers.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {D : (n : ℕ) → ProbDist (Row n) ℝ}
  {p f g : Weight} {B : ℕ → Weight} {n k m : ℕ}
variable {a : Row n}

def children (f : Weight) (n : ℕ) (a : Row n) :=
  f (n + 1) (follow a true) + f (n + 1) (follow a false)

structure Potential (f : Weight) : Prop where
  nonneg : ∀ n a, 0 ≤ f n a
  step : ∀ n a, 2 * f n a ≤ children f n a

def retain (f : Weight) : Weight
  | 0, a => f 0 a
  | n + 1, a =>
    retain f n (Fin.init a) *
      if 0 < children f n (Fin.init a) then 2 * f (n + 1) a / children f n (Fin.init a) else 1

theorem retain_follow (f : Weight) (a : Row n) (b : Bool) :
    retain f (n + 1) (follow a b) = retain f n a *
      if 0 < children f n a then 2 * f (n + 1) (follow a b) / children f n a else 1 := by
  simp only [retain, follow, Fin.init_snoc]

theorem Inactive.retain (h : Inactive f n a) : Inactive (BinaryEvidence.retain f) n a := by
  intro b
  rw [retain_follow]
  split
  · next hp =>
    rw [h, show children f n a = 2 * f n a by rw [children, h, h, two_mul]] at *
    rw [div_self hp.ne', mul_one]
  rw [mul_one]

namespace Potential
variable (hf : Potential f)
include hf

theorem retained (n : ℕ) (a : Row n) : retain f n a ∈ Icc 0 (f n a) := by
  induction n with
  | zero => exact ⟨hf.nonneg _ _, le_rfl⟩
  | succ n ih =>
    obtain ⟨⟨b, a⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective a
    change retain f (n + 1) (follow a b) ∈ Icc 0 (f (n + 1) (follow a b))
    rw [retain_follow]
    have hh := hf.nonneg (n + 1) (follow a b)
    have hu := (mul_le_mul_of_nonneg_left (ih a).2 zero_le_two).trans (hf.step n a)
    split
    · next hp =>
      refine ⟨mul_nonneg (ih a).1 (div_nonneg (mul_nonneg zero_le_two hh) hp.le), ?_⟩
      rw [← mul_div_assoc, div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right hu hh]
    · next hn =>
      rw [mul_one]
      exact ⟨(ih a).1, le_trans (by linarith only [hu, not_lt.mp hn]) hh⟩

theorem capital (hp : FairTree p) : Capital p (retain f) := by
  refine ⟨fun n a => (hf.retained n a).1, fun n a => ?_⟩
  rw [hp.half, hp.half, retain_follow, retain_follow, ← mul_add, ← mul_add]
  split
  · next hc =>
    rw [← add_div, ← mul_add, ← children, mul_div_cancel_right₀ _ hc.ne']
    ring
  ring

omit [MeasurableSpace Ω] in
theorem alive {X : ℕ → Ω → Bool} {ω : Ω} (hn : 0 < retain f n (history X n ω)) (hk : k ≤ n) :
    0 < f k (history X k ω) := by
  suffices 0 < retain f k (history X k ω) from this.trans_le (hf.retained k _).2
  induction n, hk using Nat.le_induction with
  | base => exact hn
  | succ n hn' ih =>
    apply ih
    refine lt_of_le_of_ne (hf.retained _ _).1 fun he => ?_
    rw [history_succ, retain_follow, ← he, zero_mul] at hn
    exact lt_irrefl _ hn

end Potential

/-- A sequence of separate bounded potentials. Their upper bounds may
grow as long as the reciprocal series diverges. -/
theorem potential_recurrence (hX : ∀ m, MeasurePreserving (history X m) P (D m).toPMF.toMeasure)
    (hp : Coherent (fun j a => D j a)) (ht : FairTree (fun j a => D j a))
    (hs : Separate B) {L : ℕ → ℝ}
    (hb : ∀ᶠ j in atTop, Potential (B j) ∧ (∀ a, B j 0 a = 1) ∧ ∀ n a, B j n a < L j)
    (hl : ∀ j, 1 ≤ L j) (hd : ¬Summable fun j => (L j)⁻¹) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ∀ n, 0 < B j n (history X n ω) := by
  have hi : Separate (fun j => retain (B j)) := fun i j hij n a =>
    (hs i j hij n a).imp (fun h => h.retain) (fun h => h.retain)
  have he := stop_recurrence hX hp ht hi
    (hb.mono fun _ hj => ⟨hj.1.capital ht, fun a => hj.2.1 a⟩) hl hd
  filter_upwards [he] with ω hω
  refine (hω.and_eventually hb).mono fun j hj n => ?_
  rcases hj.1 with ⟨k, hk⟩ | hh
  · exact (hk.not_gt (((hj.2.1.retained k _).2).trans_lt (hj.2.2.2 k _))).elim
  obtain ⟨k, hk, hn⟩ := (hh.and_eventually (eventually_ge_atTop n)).exists
  exact hj.2.1.alive ((by norm_num : (0 : ℝ) < 1 / 2).trans hk) hn

end Rati.SLT.BinaryEvidence
