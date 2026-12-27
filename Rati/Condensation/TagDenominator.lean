/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TagDivisibility

/-!
# Denominators of tags supplied by the word

A single nonempty inspection forces the probability of each label
to have the word denominator. A distinguished letter with all
other weights divisible by b imposes a stronger restriction as
the order of inspection increases.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E D : Type} [Fintype E] [Fintype D] {μ : Law E} {κ : Law D}
    {n r : ℕ} {d : (Fin n → E) → Fin n → D} {g : D → ℤ}
    {W : E → ℕ} {N b : ℕ} {a : E}

theorem Supplies.denominator (h : Supplies μ κ n r) (l : 1 ≤ r) (k : 0 < n)
    (m : ∀ x, (W x : ℝ) = N * μ.p x) (y : D) :
    ∃ t : ℕ, (t : ℝ) = (N:ℝ)^n * κ.p y := by
  classical
  obtain ⟨d,h⟩ := h
  let i : Fin n := ⟨0,k⟩
  have u : Injective (fun _ : Fin 1 => i) := fun _ _ _ => Subsingleton.elim _ _
  have p : (μ.iid n).mass (fun w => d w i) y = κ.p y :=
    ((h u l).map (fun w => (w 0).2) y).trans
      ((((μ.prod κ).iid_at 1 0).comp (μ.prod_snd κ)) y)
  obtain ⟨t,y⟩ := word_denominator (fun w => d w i) m y
  exact ⟨t,by rwa [Nat.cast_pow,p] at y⟩

private theorem centered_indicator (κ : Law D) [DecidableEq D] {t q : ℕ} {y : D}
    (a : (t : ℝ) = q * κ.p y) :
    κ.p.expect (fun j => (((if j = y then (q:ℤ) else 0) - t : ℤ) : ℝ)) = 0 := by
  push_cast
  rw [ProbDist.expect_sub,ProbDist.expect_const,a,ProbDist.expect]
  simp [mul_comm]

theorem Supplies.residue (h : Supplies μ κ n r) (k : 0 < n)
    (m : ∀ x, (W x : ℝ) = N * μ.p x)
    (o : Nat.Coprime b (W a)) (v : ∀ x, x ≠ a → b ∣ W x)
    {y : D} {t q : ℕ} (p : (t : ℝ) = q * κ.p y) :
    b^r ∣ t ∨ b^r ∣ q - t := by
  classical
  obtain ⟨d,h⟩ := h
  let f := fun j => (if j = y then (q:ℤ) else 0) - t
  have e := tag_divides h ⟨0,k⟩ m o v (g := f) (centered_indicator κ p)
  unfold f at e
  split at e
  · right
    have l : t ≤ q := by
      exact_mod_cast (p.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg q) (κ.p.le_one _)))
    simpa [← Int.ofNat_sub l] using e
  left
  simpa only [zero_sub,Int.natAbs_neg,Int.natAbs_natCast] using e

/-- A nontrivial output probability gives an order bound that
depends on its denominator alone. -/
theorem Supplies.power_lt (h : Supplies μ κ n r) (k : 0 < n)
    (m : ∀ x, (W x : ℝ) = N * μ.p x)
    (o : Nat.Coprime b (W a)) (v : ∀ x, x ≠ a → b ∣ W x)
    {y : D} {t q : ℕ} (p : (t : ℝ) = q * κ.p y) (l : 0 < t) (u : t < q) :
    b^r < q := by
  rcases h.residue k m o v p with e|e
  · exact (Nat.le_of_dvd l e).trans_lt u
  exact (Nat.le_of_dvd (by omega) e).trans_lt (by omega)

end Rati.Condensation.TwoReader.Experiment
