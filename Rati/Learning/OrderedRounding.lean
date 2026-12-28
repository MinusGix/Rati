/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Screening

/-! # Rounding retention probabilities on a finite ordered sample

A deterministic rule can approximate all increasing reports at once.
Process the largest scores first, rounding each probability to keep
the running mass error within half the largest atom. Subtracting the
smallest report value proves the error bound by induction.
-/

noncomputable section
namespace Rati.Learning
open Set
open scoped BigOperators

variable {α : Type*} {Z U V f w : α → ℝ} {δ : ℝ}

def BinaryRule (V : α → ℝ) : Prop := ∀ x, V x = 0 ∨ V x = 1

theorem BinaryRule.unit (h : BinaryRule V) (x : α) : V x ∈ Icc (0 : ℝ) 1 := by
  rcases h x with hx | hx <;> simp [hx]

private theorem round_step {u a e : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) δ)
    (he : |e| ≤ δ / 2) :
    ∃ v : ℝ, (v = 0 ∨ v = 1) ∧ |a * (u - v) + e| ≤ δ / 2 := by
  obtain ⟨hl, hr⟩ := abs_le.mp he
  have hn := mul_nonneg ha.1 hu.1
  have hh := mul_le_of_le_one_right ha.1 hu.2
  rcases le_total (a * u + e) (δ / 2) with h | h
  · exact ⟨0, Or.inl rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨1, Or.inr rfl, abs_le.mpr ⟨by linarith only [h, ha.2], by linarith only [hr, hh]⟩⟩

theorem round_ordered (Z : α → ℝ) (hw : ∀ x, w x ∈ Icc (0 : ℝ) δ) (hd : 0 ≤ δ)
    (hu : ∀ x, U x ∈ Icc (0 : ℝ) 1) (s : Finset α) :
    ∃ V : α → ℝ, BinaryRule V ∧ ∀ (f : α → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x ∈ s, f x ∈ Icc (0 : ℝ) M) →
      (∀ x ∈ s, ∀ y ∈ s, Z x ≤ Z y → f x ≤ f y) →
      |∑ x ∈ s, w x * (U x - V x) * f x| ≤ δ / 2 * M := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨fun _ => 0, fun _ => Or.inl rfl, fun _ _ h _ _ => ?_⟩
      simpa only [Finset.sum_empty, abs_zero] using mul_nonneg (div_nonneg hd zero_le_two) h
    obtain ⟨a, ha, hm⟩ := s.exists_min_image Z hs
    let t := s.erase a
    obtain ⟨V, hv, hi⟩ := ih t (Finset.erase_ssubset ha)
    let E := fun x => w x * (U x - V x)
    have h₀ : |∑ x ∈ t, E x| ≤ δ / 2 := by
      simpa only [E, mul_one] using hi (fun _ => 1) 1 zero_le_one
        (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ _ _ => le_rfl)
    obtain ⟨v, hb, hr⟩ := round_step (hu a) (hw a) h₀
    let W := Function.update V a v
    refine ⟨W, ?_, ?_⟩
    · intro x
      by_cases h : x = a
      · simpa [h, W] using hb
      simpa [W, h] using hv x
    intro f M _ hf ho
    have hh (x) (hx : x ∈ t) := Finset.mem_of_mem_erase hx
    have ht := hi (fun x => f x - f a) (M - f a) (sub_nonneg.mpr (hf a ha).2)
      (fun x hx => ⟨sub_nonneg.mpr (ho a ha x (hh x hx) (hm x (hh x hx))),
        sub_le_sub (hf x (hh x hx)).2 le_rfl⟩)
      (fun x hx y hy hxy => sub_le_sub (ho x (hh x hx) y (hh y hy) hxy) le_rfl)
    have he : (∑ x ∈ s, w x * (U x - W x) * f x) =
        (w a * (U a - v) + ∑ x ∈ t, E x) * f a +
          ∑ x ∈ t, E x * (f x - f a) := by
      rw [← Finset.add_sum_erase s _ ha]
      have he' : (∑ x ∈ t, w x * (U x - W x) * f x) = ∑ x ∈ t, E x * f x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [W, Function.update_of_ne (Finset.mem_erase.mp hx).1, E]
      rw [he', show W a = v from Function.update_self ..]
      simp only [mul_sub (E _), Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hf a ha).1]
    exact (add_le_add (mul_le_mul_of_nonneg_right hr (hf a ha).1) ht).trans_eq (by ring)

section
variable [Fintype α]

theorem round_finite (Z U : α → ℝ) :
    ∃ V : α → ℝ, BinaryRule V ∧ ((∀ x, U x ∈ Icc (0 : ℝ) 1) →
      ∀ (f : α → ℝ) (M : ℝ), 0 ≤ M → (∀ x, f x ∈ Icc (0 : ℝ) M) →
      (∀ x y, Z x ≤ Z y → f x ≤ f y) → |∑ x, (U x - V x) * f x| ≤ M / 2) := by
  by_cases hu : ∀ x, U x ∈ Icc (0 : ℝ) 1
  · obtain ⟨V, hv, he⟩ := round_ordered Z (w := fun _ => 1) (δ := 1)
      (fun _ => ⟨zero_le_one, le_rfl⟩) zero_le_one hu Finset.univ
    refine ⟨V, hv, fun _ f M hm hf ho => ?_⟩
    simpa only [one_mul, one_div, inv_mul_eq_div] using
      he f M hm (fun x _ => hf x) (fun x _ y _ => ho x y)
  exact ⟨fun _ => 0, fun _ => Or.inl rfl, fun hn => (hu hn).elim⟩

/-- This choice depends on the order and the target retention probabilities.
The same output works for all nonnegative reports increasing in the score. -/
def roundRule (Z U : α → ℝ) := (round_finite Z U).choose

theorem roundRule_binary (Z U : α → ℝ) : BinaryRule (roundRule Z U) :=
  (round_finite Z U).choose_spec.1

theorem roundRule_error (hu : ∀ x, U x ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x, 0 ≤ f x) (hs : 0 < ∑ x, f x)
    (ho : ∀ x y, Z x ≤ Z y → f x ≤ f y) (hd : 0 ≤ δ)
    (hm : ∀ x, f x ≤ δ * ∑ y, f y) :
    |(∑ x, U x * f x) / (∑ x, f x) - (∑ x, roundRule Z U x * f x) / (∑ x, f x)| ≤
      δ / 2 := by
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  refine le_trans ((round_finite Z U).choose_spec.2 hu f _ (mul_nonneg hd hs.le)
    (fun x => ⟨hf x, hm x⟩) ho) (le_of_eq ?_)
  ring

end

/-- A denominator increasing in the same score as the report cannot enlarge
the largest atom after normalization. -/
theorem ratio_atom_bound [Fintype α] {B : α → ℝ}
    (hb : ∀ x, 0 < B x) (hf : ∀ x, 0 ≤ f x)
    (h₁ : ∀ x y, Z x ≤ Z y → B x ≤ B y) (h₂ : ∀ x y, Z x ≤ Z y → f x ≤ f y)
    (hd : 0 ≤ δ) (hm : ∀ x, f x * B x ≤ δ * ∑ y, f y * B y) (x : α) :
    f x ≤ δ * ∑ y, f y := by
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image Z ⟨x, Finset.mem_univ _⟩
  refine (h₂ x a (ha x (Finset.mem_univ _))).trans ?_
  rw [← mul_le_mul_iff_left₀ (hb a), mul_assoc, Finset.sum_mul]
  refine (hm a).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) hd)
  exact mul_le_mul_of_nonneg_left (h₁ y a (ha y hy)) (hf y)

section
variable {β γ : Type*} [Fintype γ]

/-- Round independently within each block. Evaluating at x only uses
the scores and target probabilities in the block indexed by (e x).1. -/
def roundBlocks (e : α ≃ β × γ) (Z U : α → ℝ) (x : α) : ℝ :=
  let r := fun c => e.symm ((e x).1, c)
  roundRule (Z ∘ r) (U ∘ r) (e x).2

theorem roundBlocks_binary (e : α ≃ β × γ) (Z U : α → ℝ) :
    BinaryRule (roundBlocks e Z U) := fun _ => roundRule_binary _ _ _

theorem roundBlocks_error [Fintype α] [Finite β] (e : α ≃ β × γ)
    (hu : ∀ x, U x ∈ Icc (0 : ℝ) 1) (hf : ∀ x, 0 ≤ f x) (hs : 0 < ∑ x, f x)
    (ho : ∀ x y, Z x ≤ Z y → f x ≤ f y) (hd : 0 ≤ δ)
    (hm : ∀ b c, f (e.symm (b, c)) ≤ δ * ∑ y, f (e.symm (b, y))) :
    |(∑ x, U x * f x) / (∑ x, f x) - (∑ x, roundBlocks e Z U x * f x) / (∑ x, f x)| ≤
      δ / 2 := by
  let _ := Fintype.ofFinite β
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, ← e.symm.sum_comp f, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro b _
  let r := fun y => e.symm (b, y)
  have hh := (round_finite (Z ∘ r) (U ∘ r)).choose_spec.2 (fun _ => hu _) (f ∘ r)
    (δ * ∑ y, f (r y)) (mul_nonneg hd (Finset.sum_nonneg fun _ _ => hf _))
    (fun y => ⟨hf _, hm b y⟩) (fun _ _ => ho _ _)
  simp only [roundBlocks, Equiv.apply_symm_apply]
  exact hh.trans_eq (by simp only [r]; ring)

end

end Rati.Learning
