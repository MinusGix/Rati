/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ExpansionError

/-!
# Round the coefficients after imposing the exact zeros

Every basis term has a real response. Taking real parts of the
coefficients before rounding therefore preserves the real part of
the target response.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {A p : ℝ} {t r b K N : ℕ}

def quantize (M : ℕ) (G : Config Q t → ℂ)
    (c : Index Q t → ℂ) (f : Index Q t → Config Q t → ℂ) (x : Config Q t) :=
  G x + ∑ i, snap M (c i) * f i x

theorem quantize_eq (M : ℕ) (G : Config Q t → ℂ)
    (c : Index Q t → ℂ) {f : Index Q t → Config Q t → ℂ}
    (u : ∀ i, Protected r A (f i)) {x : Config Q t} {j : Node Q}
    (v : Tolerates r x j) : quantize M G c f x = G x := by
  have z (i) := (u i).vanish x j v
  simp only [quantize,z,mul_zero,sum_const_zero,add_zero]

theorem quantize_grid (B : Block Q K N (accuracy A)) (k : Q.natDegree ≤ K) (n : 0 < N)
    {G : Config Q t → ℂ} (a : Box (point Q) (fun _ => K) G)
    (c : Index Q t → ℂ) {f : Index Q t → Config Q t → ℂ}
    (u : ∀ i, Protected r A (f i)) (w : Slot t → Input B.size) :
    Mesh (N ^ ((b + B.precision * 8) * t))
      (response (B.u ∘ w) (quantize (N^(b*t)) G c f)) := by
  unfold quantize
  rw [response_add,response_sum,add_mul,pow_add]
  refine ((B.slot_grid a _).scale (dvd_mul_left _ _)).add (Mesh.sum fun i _ => ?_)
  rw [response_mul]
  exact (snap_grid (pow_pos n _) _).mul (B.slot_grid ((u i).degree.mono fun _ => k) _)

theorem real_error {I : Type} [Fintype I] (M : ℕ) (g : ℂ) (c z : I → ℂ)
    (e : ∀ i, ((z i).re : ℂ) = z i) :
    (g + ∑ i, snap M (c i) * z i).re - (g + ∑ i, c i * z i).re =
    (∑ i, (snap M (c i) - ↑(c i).re) * z i).re := by
  have l (i) : ((c i).re * z i : ℂ).re = (c i * z i).re := by
    rw [← e i]
    simp
  simp only [Complex.add_re,add_sub_add_left_eq_sub,sub_mul,sum_sub_distrib,
    Complex.sub_re,Complex.re_sum,l]

theorem Bounds.rounding (s : Bounds Q A) (h : Bias Q p)
    (B : Block Q K N (accuracy A)) (k : Q.natDegree ≤ K) (n : 0 < N)
    (l : A ^ (16 * t) * (((N ^ (b * t) : ℕ) : ℝ)⁻¹ * A ^ (26 * t)) ≤ (1 / 4 : ℝ) ^ t)
    (m : 0 < t) (a : 2 * r ≤ t) {G F : Config Q t → ℂ}
    (v : Box (point Q) (fun _ => K) G) (z : ∀ y i, Near y i → F y = G y) :
    ∃ P : Config Q t → ℂ, (∀ y i, Tolerates r y i → P y = G y) ∧
      ∀ w : Slot t → Input B.size,
        Mesh (N ^ ((b + B.precision * 8) * t)) (response (B.u ∘ w) P) ∧
        |(response (B.u ∘ w) P).re - (response (B.u ∘ w) F).re| ≤ (1/4 : ℝ)^t := by
  obtain ⟨c,f,u,e⟩ := s.expansion h m a (F := F) (G := G) z
  refine ⟨quantize (N^(b*t)) G c f,fun _ _ w => quantize_eq _ _ _ u w,
    fun w => ⟨quantize_grid B k n v c u _,?_⟩⟩
  rw [funext e]
  unfold quantize
  simp only [response_add,response_sum,response_mul]
  have y (i) := (B.slot_grid ((u i).degree.mono fun _ => k) w).real (pow_pos n _)
  rw [real_error _ _ _ _ y]
  exact (Complex.abs_re_le_norm _).trans (s.snap_error_sum h B n l c u w)

end Rati.Condensation.Law.Marginal.Consensus
