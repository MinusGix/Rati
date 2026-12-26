/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Translation
import Rati.Condensation.TwoReader

/-! # Sharing a bundle of concepts

For symmetric XOR errors, each nonzero noise word forces at least one
fair bit of conditional entropy. The argument only needs exchange of error
laws, a way to recover the noise, and separation on nonzero words.
-/

noncomputable section
namespace Rati.Condensation.Bundle
open Real TwoReader Rati.Learning

variable {E V D : Type} [Fintype E] (μ : Law E) (e f : E → V) (d : E → D)

/-- The errors jointly encode the noise. Given one error the other and
the noise determine each other, as for f = e XOR d. -/
def Recovers : Prop := ∀ x y, e x = e y → (f x = f y ↔ d x = d y)

theorem accounting (recover : Recovers e f d) :
    μ.H (fun x => (e x, f x)) = μ.H d + μ.given e d := by
  rw [Law.given, add_sub_cancel]
  apply μ.H_congr
  intro x y
  simp only [Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, (recover x y h.1).mp h.2⟩,
    fun h => ⟨h.1, (recover x y h.1).mpr h.2⟩⟩

/-- Coupling saves exactly the mutual information of the two components
when scoring their joint error in place of separate marginal errors. -/
theorem strict_saving_iff :
    μ.H (fun x => (e x, f x)) < μ.H e + μ.H f ↔
      ¬ μ.Independent e f (fun _ => ()) := by
  have h := μ.submodular_iff (f := e) (g := f) (z := fun _ => ())
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [μ.H_const, add_zero] at h
  exact (lt_iff_le_and_ne.trans (and_iff_right h.1)).trans (not_congr h.2)

/-- Each active noise value pairs every possible left error with a
different right error of the same conditional probability. -/
theorem coin_bound (zero : D)
    (exchange : ∀ a b, μ.mass (fun x => (e x, d x)) (a, b) =
      μ.mass (fun x => (f x, d x)) (a, b))
    (apart : ∀ x, d x ≠ zero → e x ≠ f x) :
    (1 - μ.mass d zero) * log 2 ≤ μ.given e d := by
  classical
  have mean : (1 - μ.mass d zero) * log 2 =
      μ.p.expect (fun x => if d x = zero then 0 else log 2) := by
    rw [← μ.p.sum_eq_one, Law.mass, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : d x = zero <;> simp [h]
  rw [mean, μ.given_log]
  apply ProbDist.expect_mono
  intro x
  have pos := μ.posterior_pos e d x
  by_cases active : d x = zero
  · rw [ite_eq_left active]
    apply neg_nonneg.mpr
    apply log_nonpos pos.le
    rw [Law.posterior, div_le_iff₀ (μ.mass_pos d x), one_mul]
    apply Finset.sum_le_sum
    intro y _
    by_cases h : d y = d x <;> by_cases g : e y = e x <;> simp [h, g, μ.p.nonneg]
  · rw [ite_eq_right active]
    have cap : μ.mass (fun y => (e y,d y)) (e x,d x) +
        μ.mass (fun y => (f y,d y)) (e x,d x) ≤ μ.mass d (d x) := by
      simp only [Law.mass, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro y _
      by_cases h : d y = d x
      · have ne := apart y (h ▸ active)
        by_cases g : e y = e x
        · simp [h,g, show f y ≠ e x from fun z => ne (g.trans z.symm)]
        · by_cases j : f y = e x <;> simp [h,g,j,μ.p.nonneg]
      · simp [h]
    rw [← exchange] at cap
    have half : μ.posterior e d (d x) (e x) ≤ (2:ℝ)⁻¹ := by
      rw [Law.posterior, div_le_iff₀ (μ.mass_pos d x)]
      linarith only [cap]
    have le := log_le_log pos half
    rw [log_inv] at le
    linarith only [le]

theorem lower (zero : D) (recover : Recovers e f d)
    (exchange : ∀ a b, μ.mass (fun x => (e x, d x)) (a, b) =
      μ.mass (fun x => (f x, d x)) (a, b))
    (apart : ∀ x, d x ≠ zero → e x ≠ f x) :
    μ.H d + (1 - μ.mass d zero) * log 2 ≤ μ.H e + μ.H f := by
  have h := (μ.submodular_iff (f := e) (g := f) (z := fun _ => ())
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1
  rw [μ.H_const, add_zero, accounting μ e f d recover] at h
  exact (add_le_add_right (coin_bound μ e f d zero exchange apart) _).trans h

/-- For a uniformly translated word, errors are independent of the
reader's own word. This converts the entropy bound into a score bound. -/
theorem side {X S : Type} (s : E → S) (x : E → X)
    (invert : ∀ u v, x u = x v → (s u = s v ↔ e u = e v))
    (indep : μ.Independent e x (fun _ => ())) : μ.given s x = μ.H e := by
  have h := (μ.submodular_iff (f := e) (g := x) (z := fun _ => ())
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2.mpr indep
  rw [μ.H_const, add_zero] at h
  have eq : μ.H (fun w => (s w,x w)) = μ.H (fun w => (e w,x w)) := by
    apply μ.H_congr
    intro u v
    simp only [Prod.mk.injEq]
    exact ⟨fun a => ⟨(invert u v a.2).mp a.1,a.2⟩,
      fun a => ⟨(invert u v a.2).mpr a.1,a.2⟩⟩
  rw [Law.given, eq, h, add_sub_cancel_right]


/-- The floor applies to arbitrary private slots. Each joint error may
be a whole word. The hypotheses are stated directly on the finite law. -/
theorem worst_bound {X : Type} {Y : Finset Bool → Type}
    {x : Bool → E → X} {a : (B : Finset Bool) → E → Y B}
    (dec : Decodes x a) (zero : D) (recover : Recovers e f d)
    (exchange : ∀ i j, μ.mass (fun w => (e w, d w)) (i, j) =
      μ.mass (fun w => (f w, d w)) (i, j))
    (apart : ∀ w, d w ≠ zero → e w ≠ f w)
    (left : ∀ u v, x false u = x false v →
      (a Finset.univ u = a Finset.univ v ↔ e u = e v))
    (right : ∀ u v, x true u = x true v →
      (a Finset.univ u = a Finset.univ v ↔ f u = f v))
    (ie : μ.Independent e (x false) (fun _ => ()))
    (jf : μ.Independent f (x true) (fun _ => ())) :
    (μ.H d + (1 - μ.mass d zero) * log 2) / 2 ≤ worst μ x a := by
  apply le_trans _ (TwoReader.lower μ dec)
  apply le_max_of_le_left
  rw [side μ e _ _ left ie, side μ f _ _ right jf]
  linarith only [lower μ e f d zero recover exchange apart,
    le_max_left (μ.H e) (μ.H f), le_max_right (μ.H e) (μ.H f)]

end Rati.Condensation.Bundle
