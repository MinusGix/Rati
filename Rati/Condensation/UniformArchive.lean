/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.UniformFitting

/-!
# One archive with a uniform little-o bound

The same files enjoy the logarithmic estimate at each fixed
law and a uniform bound smaller than every positive multiple
of the square root for all sufficiently long words.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Filter Topology

variable {ε : ℝ}

theorem log_affine_below_root {A : ℝ} (a : 0 < A) (c : ℝ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * log (n + 1 : ℝ) + c ≤ ε * √(n:ℝ) := by
  let u := ε / (4 * A)
  have p : 0 < u := div_pos e (by positivity)
  have b : u * (4 * A) = ε := div_mul_cancel₀ ε (by positivity)
  let C := 2 * A * (u - 1 - log u) + c
  have v : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [v.eventually (eventually_ge_atTop (C / (ε/2)))] with n h
  have j := (div_le_iff₀ (half_pos e)).mp h
  have m : log (n + 1 : ℝ) ≤ 2 * log (1 + √(n:ℝ)) := by
    have z : (n + 1 : ℝ) ≤ (1 + √(n:ℝ))^2 := by
      rw [add_sq,sq_sqrt (Nat.cast_nonneg _)]
      linarith only [sqrt_nonneg (n:ℝ)]
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) z
  have k := log_le_sub_one_of_pos (show 0 < u * (1 + √(n:ℝ)) by positivity)
  rw [log_mul p.ne' (by positivity)] at k
  unfold C at j
  linarith only [mul_le_mul_of_nonneg_left m a.le,mul_le_mul_of_nonneg_left k a.le,j,
    congrArg (· * √(n:ℝ)) b]

theorem log_below_root (d : ℕ) (c : ℝ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, coefficient d * log (n + 1 : ℝ) + c ≤ ε * √(n:ℝ) := by
  exact log_affine_below_root (by unfold coefficient; positivity) c e

variable {E X : Type} [Fintype E] [Fintype X] {x : Bool → E → X}
    {s : Tables E} {z : Tables (X × X)}

omit [Fintype X] in
theorem Chosen.uniform [Finite X] (h : Chosen x s) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Type) [Fintype F] (ν : Law F) (p : F → E),
      let y := fun i => x i ∘ p
      objective (ν.iid n) (words n y) (s n ∘ word n p) ≤
        n * singleRate ν y + ε * √(n:ℝ) := by
  obtain ⟨C,_,u⟩ := uniform_rate x (half_pos e)
  let d := Fintype.card E
  let c := C + (1 + log 3 + log (d + 3 : ℝ))
  filter_upwards [log_below_root d c (half_pos e),eventually_gt_atTop 0] with n k pos
  have : NeZero n := ⟨pos.ne'⟩
  intro F _ ν p y
  refine (h.estimate ν p n).trans ((add_le_add (u n ν p) (fee_bound d n)).trans ?_)
  unfold c at k
  linarith only [k]

theorem Chosen.uniform_archive [Nonempty X] (h : Chosen (pair X) z) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Archive (z n) (ε * √(n:ℝ)) := by
  filter_upwards [h.uniform e] with n u
  refine ⟨(h.archive n).1,?_⟩
  intro F _ ν y
  refine ⟨raw_decodes _ _,((h.archive n).2 ν y).2.1,?_⟩
  have eq : (fun i => pair X i ∘ reports y) = y := funext fun i => by cases i <;> rfl
  rw [raw_worst]
  simpa only [eq] using u F ν (reports y)

/-- A single sequence, three bounds. The uniform threshold
depends on the alphabet and ε. Only the constant in the final
logarithmic estimate may also depend on the source. -/
theorem adaptive_archive (X : Type) [Fintype X] [Nonempty X] :
    let d := Fintype.card (X × X)
    ∃ z : Tables (X × X), (∀ n, Archive (z n) (allowance d n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Archive (z n) (ε * √(n:ℝ))) ∧
      ∀ {F : Type} [Fintype F] (μ : Law F) (x : Bool → F → X),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, [NeZero n] →
          let y := words n x
          let t := z n ∘ word n (reports x)
          worst (μ.iid n) y (raw y t) ∈ Icc (n * singleRate μ x)
            (n * singleRate μ x + coefficient d * log (n + 1 : ℝ) + C) := by
  intro d
  obtain ⟨s,h⟩ := tables (pair X)
  exact ⟨s,h.archive,fun _ => h.uniform_archive,h.logarithmic⟩

end Rati.Condensation.TwoReader.Histogram
