/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Entropy

/-!
# Conditional independence and equality in submodularity

When the conditioning label can be read off either view, compare their
joint law with the law obtained by sampling independently on each fibre.
Use the full product of the realized alphabets, including missing pairs.
-/

noncomputable section
namespace Rati.Condensation.Law

open Rati.Learning

variable {E X Y Z : Type} [Fintype E] (μ : Law E)

private theorem gibbs {T : Type} (s : Finset T) (p q : T → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hq : ∀ a ∈ s, 0 ≤ q a)
    (ac : ∀ a ∈ s, p a ≠ 0 → q a ≠ 0)
    (sp : ∑ a ∈ s, p a = 1) (sq : ∑ a ∈ s, q a = 1) :
    0 ≤ ∑ a ∈ s, p a * Real.log (p a / q a) ∧
    ((∑ a ∈ s, p a * Real.log (p a / q a)) = 0 ↔ ∀ a ∈ s, p a = q a) := by
  have le : ∀ a ∈ s, p a - q a ≤ p a * Real.log (p a / q a) :=
    fun a ha => sub_le_mul_log_div (hp a ha) (hq a ha) (ac a ha)
  have zero : ∑ a ∈ s, (p a - q a) = 0 := by rw [Finset.sum_sub_distrib, sp, sq, sub_self]
  refine ⟨zero ▸ Finset.sum_le_sum le, ?_, ?_⟩
  · intro he a ha
    have tight := (Finset.sum_eq_sum_iff_of_le le).mp (zero.trans he.symm) a ha
    by_contra hne
    exact (sub_lt_mul_log_div (hp a ha) (hq a ha) (ac a ha) hne).ne tight
  · intro h
    apply Finset.sum_eq_zero
    intro a ha
    rw [h a ha]
    by_cases hn : q a = 0
    · simp [hn]
    · simp [div_self hn]

/-- The cross-multiplied conditional independence test for views with a
common deterministic subrecord. Only positive conditioning fibres occur. -/
def Independent (f : E → X) (g : E → Y) (z : E → Z) : Prop :=
  ∀ x y, z x = z y → μ.mass (fun w => (f w, g w)) (f x, g y) * μ.mass z (z x) =
    μ.mass f (f x) * μ.mass g (g y)

theorem submodular_iff {f : E → X} {g : E → Y} {z : E → Z}
    (left : Function.FactorsThrough z f) (right : Function.FactorsThrough z g) :
    μ.H (fun w => (f w, g w)) + μ.H z ≤ μ.H f + μ.H g ∧
    (μ.H (fun w => (f w, g w)) + μ.H z = μ.H f + μ.H g ↔ μ.Independent f g z) := by
  classical
  have ne : Nonempty E := by
    by_contra! h
    simpa using μ.p.sum_eq_one
  have : Nonempty Z := ne.map z
  obtain ⟨l, hl⟩ := (Function.factorsThrough_iff z).mp left
  obtain ⟨r, hr⟩ := (Function.factorsThrough_iff z).mp right
  have L (w : E) : l (f w) = z w := (congrFun hl w).symm
  have R (w : E) : r (g w) = z w := (congrFun hr w).symm
  let pair := fun w => (f w, g w)
  let s := Finset.univ.image f ×ˢ Finset.univ.image g
  let p := μ.mass pair
  let q := fun a : X × Y => μ.mass g a.2 *
    (if r a.2 = l a.1 then μ.mass f a.1 / μ.mass z (l a.1) else 0)
  have covers (w) : pair w ∈ s := by simp [s, pair]
  have sp : ∑ a ∈ s, p a = 1 := by
    simpa [p, μ.p.sum_eq_one] using μ.group_on pair s covers (fun _ => 1)
  have sq : ∑ a ∈ s, q a = 1 := by
    have sf : ∑ a ∈ Finset.univ.image f, μ.mass f a = 1 := by
      simpa [μ.p.sum_eq_one] using μ.group f (fun _ => 1)
    rw [Finset.sum_product, ← sf]
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    change (∑ b ∈ Finset.univ.image g, μ.mass g b *
      (if r b = l (f x) then μ.mass f (f x) / μ.mass z (l (f x)) else 0)) = _
    rw [μ.group g (fun b => if r b = l (f x) then μ.mass f (f x) / μ.mass z (l (f x)) else 0)]
    have shift (a b : ℝ) (P : Prop) [Decidable P] :
        a * (if P then b else 0) = (if P then a else 0) * b := by split <;> simp
    simp_rw [L, R, shift]
    rw [← Finset.sum_mul]
    change μ.mass z (z x) * _ = _
    exact mul_div_cancel₀ _ (μ.mass_pos z x).ne'
  have qpair (w) : q (pair w) = μ.mass g (g w) * (μ.mass f (f w) / μ.mass z (z w)) := by
    simp [q, pair, R, L]
  have ac : ∀ a ∈ s, p a ≠ 0 → q a ≠ 0 := by
    intro a _ ha
    obtain ⟨w, rfl⟩ := (μ.mass_pos_iff pair a).mp
      (lt_of_le_of_ne (μ.mass_nonneg pair a) (Ne.symm ha))
    rw [qpair]
    exact (mul_pos (μ.mass_pos g w) (div_pos (μ.mass_pos f w) (μ.mass_pos z w))).ne'
  have hq : ∀ a ∈ s, 0 ≤ q a := by
    intro a _
    apply mul_nonneg (μ.mass_nonneg _ _)
    split
    · exact div_nonneg (μ.mass_nonneg _ _) (μ.mass_nonneg _ _)
    · exact le_rfl
  have iden : (∑ a ∈ s, p a * Real.log (p a / q a)) =
      μ.H f + μ.H g - (μ.H pair + μ.H z) := by
    rw [μ.group_on pair s covers (fun a => Real.log (p a / q a))]
    simp only [H, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [Real.log_div (μ.mass_pos pair w).ne' (ac _ (covers w) (μ.mass_pos pair w).ne'),
      qpair, Real.log_mul (μ.mass_pos g w).ne'
        (div_pos (μ.mass_pos f w) (μ.mass_pos z w)).ne',
      Real.log_div (μ.mass_pos f w).ne' (μ.mass_pos z w).ne']
    ring
  obtain ⟨bound, tight⟩ := gibbs s p q (fun a _ => μ.mass_nonneg pair a) hq ac sp sq
  rw [iden, sub_nonneg] at bound
  rw [iden, sub_eq_zero, eq_comm (a := μ.H f + μ.H g)] at tight
  refine ⟨bound, tight.trans ?_⟩
  constructor
  · intro eq x y he
    have e := eq (f x, g y) (by simp [s])
    simp only [q, p, R, L, ← he, ↓reduceIte] at e
    rw [e, mul_assoc, div_mul_cancel₀ _ (μ.mass_pos z x).ne', mul_comm]
  · intro ind a ha
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp ha
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hx
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hy
    rw [← show (f x, g y) = a from Prod.ext hx hy]
    simp only [q, p, L, R]
    split
    · next he =>
      rw [← mul_div_assoc, mul_comm (μ.mass g _)]
      exact (eq_div_iff (μ.mass_pos z x).ne').mpr (ind x y he.symm)
    · next he =>
      rw [mul_zero]
      apply le_antisymm _ (μ.mass_nonneg _ _)
      by_contra! hpos
      obtain ⟨w, hw⟩ := (μ.mass_pos_iff pair _).mp hpos
      exact he ((right (congrArg Prod.snd hw).symm).trans (left (congrArg Prod.fst hw)))

/-- Independent views can be spliced whenever their conditioning labels agree. -/
theorem Independent.splice {μ : Law E} {f : E → X} {g : E → Y} {z : E → Z}
    (h : μ.Independent f g z) {x y : E} (he : z x = z y) :
    ∃ w, f x = f w ∧ g w = g y := by
  have hp := mul_pos (μ.mass_pos f x) (μ.mass_pos g y)
  rw [← h x y he] at hp
  obtain ⟨w, hw⟩ := (μ.mass_pos_iff _ _).mp (pos_of_mul_pos_left hp (μ.mass_pos z x).le)
  exact ⟨w, (congrArg Prod.fst hw).symm, congrArg Prod.snd hw⟩

/-- Finite Lemma 5.14. A record recoverable from either view separately is
recoverable from the conditioning label. For arbitrary observations Y₁ and Y₂,
take the views to be (C, Y₁) and (C, Y₂), with conditioning label C. -/
theorem Independent.common {μ : Law E} {f : E → X} {g : E → Y} {z : E → Z}
    (h : μ.Independent f g z) {S : Type} {s : E → S}
    (left : Function.FactorsThrough s f) (right : Function.FactorsThrough s g) :
    Function.FactorsThrough s z := by
  intro x y he
  obtain ⟨w, hx, hy⟩ := h.splice he
  exact (left hx).trans (right hy)

end Rati.Condensation.Law
