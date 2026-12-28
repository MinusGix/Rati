/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.VisibleValues

/-!
# Expressing positive values as sums of repeatable probabilities

Once there is a single nonconstant repeatable bit, independently
split by that bit until every piece lies strictly between zero
and one at all the visible embeddings.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set Filter Topology TwoReader.Experiment
variable {E : Type} [Fintype E] {σ : Law E}

def splitValues (σ : Law E) := {q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ Recurring σ q}

def realPlace (σ : Law E) : sourceField σ →ₐ[ℚ] ℝ :=
  { (sourceField σ).subtype with commutes' := fun q => map_ratCast (sourceField σ).subtype q }

theorem realPlace_mem (σ : Law E) : realPlace σ ∈ places σ :=
  ⟨(sourceRing σ).subtype,fun i => (σ.pos i).le,fun _ _ => rfl⟩

theorem split_iff (x : sourceField σ) :
    x.val ∈ splitValues σ ↔ Mixed σ ∧ x.val ∈ sourceRing σ ∧
      ∀ ι ∈ places σ, ι x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun ⟨p,h⟩ => ?_,fun ⟨m,a,t⟩ => ?_⟩
  · obtain ⟨b,c,_,v⟩ := (recurring_places_iff p).mp h
    exact ⟨b,c,v⟩
  have p : x.val ∈ Ioo (0 : ℝ) 1 := t _ (realPlace_mem σ)
  exact ⟨p,(recurring_places_iff p).mpr ⟨m,a,x.property,t⟩⟩

theorem split_data (a : (splitValues σ).Nonempty) :
    Mixed σ ∧ ∃ q : sourceField σ, q.val ∈ sourceRing σ ∧
      ∀ ι ∈ places σ, ι q ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨y,v⟩ := a
  obtain ⟨h,m,t⟩ := (split_iff ⟨y,v.2.field⟩).mp v
  exact ⟨h,_,m,t⟩

private theorem split_small (q x : sourceField σ)
    (a : ∀ ι ∈ places σ, ι q ∈ Ioo (0 : ℝ) 1) (b : ∀ ι ∈ places σ, 0 < ι x) :
    ∃ n : ℕ, ∀ j k : ℕ, j+k = n →
      ∀ ι ∈ places σ, ι (x*q^j*(1-q)^k) ∈ Ioo (0 : ℝ) 1 := by
  let z (ι : sourceField σ →ₐ[ℚ] ℝ) := max (ι q) (1-ι q)
  have h : ∀ᶠ n : ℕ in atTop, ∀ ι ∈ places σ, ι x * z ι ^ n < 1 := by
    refine (places_finite σ).eventually_all.mpr fun ι u => ?_
    obtain ⟨l,r⟩ := a ι u
    have d := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ z ι from l.le.trans (le_max_left _ _))
      (show z ι < 1 from max_lt r (by linarith))
    exact (d.const_mul (ι x)).eventually_lt_const (by simp)
  obtain ⟨n,t⟩ := h.exists
  refine ⟨n,fun j k e ι u => ?_⟩
  obtain ⟨l,r⟩ := a ι u
  have v := b ι u
  have w := sub_pos.mpr r
  rw [map_mul,map_mul,map_pow,map_pow,map_sub,map_one,mul_assoc]
  refine ⟨by positivity,lt_of_le_of_lt ?_ (t ι u)⟩
  rw [← e,pow_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ l.le (le_max_left _ _) _)
      (pow_le_pow_left₀ w.le (le_max_right _ _) _) (by positivity)
      (pow_nonneg (l.le.trans (le_max_left _ _)) _)) v.le

/-- Every strictly positive element in the intersection is a finite
sum of repeatable probabilities, with no real coefficients. -/
theorem sum_of_positive (a : (splitValues σ).Nonempty) (x : sourceField σ)
    (b : Positive σ x.val) : x.val ∈ AddSubmonoid.closure (splitValues σ) := by
  obtain ⟨m,q,r,t⟩ := split_data a
  obtain ⟨i,p⟩ := (positive_iff_places x.property).mp b
  obtain ⟨n,l⟩ := split_small q x t p
  have v (d j k : ℕ) (u : j+k+d = n) :
      (x*q^j*(1-q)^k).val ∈ AddSubmonoid.closure (splitValues σ) := by
    induction d generalizing j k with
    | zero =>
      have y : (x*q^j*(1-q)^k).val ∈ sourceRing σ :=
        mul_mem (mul_mem i (pow_mem r _)) (pow_mem (sub_mem (one_mem _) r) _)
      exact AddSubmonoid.subset_closure ((split_iff _).mpr ⟨m,y,l _ _ u⟩)
    | succ d ih =>
      rw [show x*q^j*(1-q)^k = x*q^(j+1)*(1-q)^k + x*q^j*(1-q)^(k+1) by ring]
      exact add_mem (ih _ _ (by omega : j+1+k+d = n)) (ih _ _ (by omega : j+(k+1)+d = n))
  simpa using v n 0 0 (by simp)

end Rati.Condensation.Law.Marginal.Arithmetic
