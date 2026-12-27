/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitOrderRows
import Rati.Condensation.RadicalSteps
import Rati.Condensation.RadicalRows

/-!
# Every finite inspection threshold on the same bit
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Filter
variable {σ τ : Law Bool} {Q : ℤ[X]} {d r : ℕ}

theorem bit_tag_cutoff (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q))
    (a : ∀ j, OrderValue Q (σ.p true) r (τ.p j))
    (h : ¬∀ j, OrderValue Q (σ.p true) (r+1) (τ.p j)) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ExactCode σ (fun _ => id) (withTag σ id τ) n k 0 ↔ k ≤ r+1 := by
  have s := (bit_order_tag_iff i z l b).mpr a
  refine ((eventually_gt_atTop 0).and (supply_eventually_iff.mpr s)).mono
    fun n w k => ⟨fun g => le_of_not_gt fun v => ?_,fun v => tag_iff.mpr (w.2.mono v)⟩
  exact h ((bit_order_tag_iff i z l b).mp ⟨n,w.1,(tag_iff.mp g).mono v⟩)

/-- At a noncopyable dth root of one half, the fractional part of
d^r r! p admits exactly r derivatives of cancellation. -/
theorem step_value (l : 0 < d) (u : ¬∃ k, d = 2 ^ k) (v : σ.p true ^ d = 1 / 2) (r : ℕ) :
    let q := Int.fract (stepSize d r * σ.p true)
    q ∈ Ioo (0 : ℝ) 1 ∧ OrderValue (radical 2 d) (σ.p true) r q ∧
      OrderValue (radical 2 d) (σ.p true) r (1 - q) ∧
      ¬ OrderValue (radical 2 d) (σ.p true) (r+1) q := by
  let Q := radical 2 d
  have i := radical_irreducible Nat.prime_two l
  have z : aeval (σ.p true) Q = 0 := radical_root Nat.prime_two (by simpa using v)
  let t := stepSize d r * σ.p true
  obtain ⟨P,b,e,a⟩ := step_polynomial l z r
  let F := P - C ⌊t⌋
  have c : aeval (σ.p true) F = Int.fract t := by
    unfold F
    rw [map_sub,e,aeval_C]
    rfl
  have m : derivative F = Q ^ r * C (1 + d * b) := by simp [F,a,Q]
  have no : ¬∃ G, Contact (σ.p true) (Int.fract t) (r+2) G := by
    rw [← c, raise_iff i z m]
    exact fun w => u (step_obstruction l b w)
  have y : 0 < Int.fract t := (Int.fract_nonneg _).lt_of_ne fun g =>
    no ⟨0,by simp [Contact,← g]⟩
  have f := Int.fract_lt_one t
  refine ⟨⟨y,f⟩,⟨F,c,⟨_,m⟩,fun _ x p b => ?_⟩,
    ⟨1 - F,by rw [map_sub,c,map_one],?_,fun _ x p b => ?_⟩,fun w => ?_⟩
  · rw [half_unique l v x p b,c]
    exact y
  · rw [map_sub,derivative_one,zero_sub,m]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  · rw [half_unique l v x p b,map_sub,map_one,c]
    exact sub_pos.mpr f
  exact no ((order_value_iff i z).mp w).2

/-- One fixed source and one binary tag suffice to exhibit each
positive finite cutoff. Only the requested tag bias changes. -/
theorem radical_cutoff (l : 0 < d) (u : ¬∃ k, d = 2 ^ k) (v : σ.p true ^ d = 1 / 2) (r : ℕ) :
    ∃ τ : Law Bool, τ.p true = Int.fract (stepSize d r * σ.p true) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
        ExactCode σ (fun _ => id) (withTag σ id τ) n k 0 ↔ k ≤ r+1 := by
  obtain ⟨c,a,b,h⟩ := step_value l u v r
  have z : aeval (σ.p true) (radical 2 d) = 0 := radical_root Nat.prime_two (by simpa using v)
  refine ⟨toss _ c,rfl,bit_tag_cutoff (radical_irreducible Nat.prime_two l) z
    (by simp [radical,l.ne']) (by norm_num [radical]) (fun j => ?_) (fun g => h (g true))⟩
  cases j
  · exact b
  exact a

/-- The same cubic bias works for every cutoff. At r = 0 the tag
copies the bias, at r = 1 it has bias 3p - 2. -/
theorem cube_hierarchy :
    ∃ σ : Law Bool, σ.p true ^ 3 = 1 / 2 ∧ ∀ r : ℕ,
      ∃ τ : Law Bool, τ.p true = Int.fract (stepSize 3 r * σ.p true) ∧
        ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
          ExactCode σ (fun _ => id) (withTag σ id τ) n k 0 ↔ k ≤ r+1 := by
  obtain ⟨σ,h⟩ := half_exists (d := 3) (by decide)
  refine ⟨σ,h,radical_cutoff (by decide) ?_ h⟩
  rintro ⟨k,e⟩
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow
    (show 3 ∣ 2 ^ k by rw [← e]))

end Rati.Condensation.TwoReader.Experiment
