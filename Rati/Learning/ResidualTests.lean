/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BinaryTests

/-!
# Testing only the independent residuals of a reconstruction
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

open Module

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  {K : Channel X Y ℝ} {L : Channel X Z ℝ} {ε : ℝ}

theorem bet_nonneg (K : Channel X Y ℝ) (f : (X → ℝ) →ₗ[ℝ] ℝ) :
    0 ≤ K.optimum (bet f) := by
  have a := (bet_le_iff K f).mp (le_refl _) ∅
  simpa [show K.event ∅ = 0 from by ext; simp [event]] using a

theorem bet_abs {f : (X → ℝ) →ₗ[ℝ] ℝ} (e : f 1 = 0) (h : L.optimum (bet f) ≤ ε)
    (S : Finset Z) : |f (L.event S)| ≤ ε := by
  classical
  have u := (bet_le_iff L f).mp h
  have b : L.event S + L.event Sᶜ = 1 := by
    ext x
    exact (Finset.sum_add_sum_compl S fun i => L x i).trans (L x).sum_eq_one
  rw [← b,map_add] at e
  exact abs_le.mpr ⟨by linarith only [e,u Sᶜ],u S⟩

namespace Reconstruction

variable (r : K.Reconstruction)

/-- Failure to fit the state probabilities belongs to the kernel
of the chosen left inverse. -/
def residual : (X → ℝ) →ₗ[ℝ] LinearMap.ker r.back :=
  LinearMap.codRestrict _ (LinearMap.id - K.means.comp r.back) fun v => by
    change r.back (v - K.means (r.back v)) = 0
    rw [map_sub,r.cancel,sub_self]

omit [Fintype X] in
theorem residual_means (v : Y → ℝ) : r.residual (K.means v) = 0 := by
  apply Subtype.ext
  change K.means v - K.means (r.back (K.means v)) = 0
  rw [r.cancel,sub_self]

omit [Fintype X] in
theorem residual_one : r.residual 1 = 0 := by
  have e : K.means 1 = 1 := by ext x; exact (K x).expect_const 1
  rw [← e,r.residual_means]

abbrev Index := Fin (finrank ℝ (LinearMap.ker r.back))

theorem count : Fintype.card (Y ⊕ r.Index) = Fintype.card X := by
  have a := r.back.finrank_range_add_finrank_ker
  have e := LinearMap.range_eq_top.mpr (show Function.Surjective r.back from
    fun y => ⟨_,r.cancel y⟩)
  rw [e,finrank_top,finrank_pi,finrank_pi] at a
  simpa [Index] using a

variable (b : Basis r.Index ℝ (LinearMap.ker r.back))

/-- One scale absorbs the change of coordinates back to the
original states. The tests are signed payoffs. -/
def scale := 1 + ∑ i, ∑ x, |(b i).val x|

def check (i : r.Index) := r.scale b • ((b.coord i).comp r.residual)

theorem check_apply (i : r.Index) (v : X → ℝ) :
    r.check b i v = r.scale b * b.repr (r.residual v) i := rfl

theorem check_baseline (i : r.Index) : K.optimum (bet (r.check b i)) = 0 := by
  classical
  refine le_antisymm ((bet_le_iff K _).mpr fun S => ?_) (bet_nonneg _ _)
  rw [check_apply,event_means,residual_means,map_zero]
  simp

theorem test_bound (p : 0 ≤ ε) (h : ∀ i, L.optimum (bet (r.check b i)) ≤ ε)
    (x : X) (S : Finset Z) : r.test (.inr x) (L.event S) ≤ ε := by
  let v := r.residual (L.event S)
  have e : r.test (.inr x) (L.event S) =
      ∑ i, b.repr v i * (b i).val x :=
    let f := (LinearMap.proj x).comp (LinearMap.ker r.back).subtype
    (congrArg f (b.sum_repr v)).symm.trans
      (by rw [map_sum]; simp only [map_smul,smul_eq_mul]; rfl)
  have g (i : r.Index) : |r.scale b * b.repr v i| ≤ ε := by
    refine bet_abs (f := r.check b i) ?_ (h i) S
    rw [check_apply,residual_one,map_zero]
    simp
  have a : 0 < r.scale b := by unfold scale; positivity
  apply le_of_mul_le_mul_left _ a
  rw [e,Finset.mul_sum]
  calc
    _ ≤ ∑ i, ε * |(b i).val x| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (g i) (abs_nonneg _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_comm ε]
      apply mul_le_mul_of_nonneg_right _ p
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      exact Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun t => |(b i).val t|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ x)

end Reconstruction

/-- Retain the linear forms, so that all tests share a common
zero reward for declining a bet. -/
theorem Complete.state_bets (h : K.Complete) :
    ∃ u : X → ((X → ℝ) →ₗ[ℝ] ℝ), (∀ i, K.optimum (bet (u i)) = 0) ∧
      ∀ {A : Type*} [Fintype A] (M : Channel X A ℝ) {δ : ℝ}, 0 ≤ δ →
        (∀ i, M.optimum (bet (u i)) ≤ δ) → K.Simulates M (2*δ) := by
  obtain ⟨r⟩ := K.complete_iff_reconstruction.mp h
  let b := finBasis ℝ (LinearMap.ker r.back)
  let e := Fintype.equivOfCardEq r.count
  let f : Y ⊕ r.Index → ((X → ℝ) →ₗ[ℝ] ℝ) :=
    Sum.elim (fun y => r.test (.inl y)) (r.check b)
  refine ⟨f ∘ e.symm,fun x => ?_,?_⟩
  · rw [Function.comp_apply]
    cases e.symm x with
    | inl y => exact r.baseline (.inl y)
    | inr i => exact r.check_baseline b i
  intro A a M δ d g
  have t (i) : M.optimum (bet (f i)) ≤ δ := by simpa using g (e i)
  rw [two_mul]
  exact r.simulate (fun y => (bet_le_iff M _).mp (t (.inl y)))
    (r.test_bound b d (fun i => t (.inr i)))

/-- For a complete observation, one fixed binary bet per hidden
state suffices, independently of the size of the rival experiment.
Its optimal value at the reference is zero. -/
theorem Complete.state_tests (h : K.Complete) :
    ∃ u : X → X → Bool → ℝ, (∀ i, K.optimum (u i) = 0) ∧
      ∀ {A : Type*} [Fintype A] (M : Channel X A ℝ) {δ : ℝ}, 0 ≤ δ →
        (∀ i, M.optimum (u i) ≤ δ) → K.Simulates M (2*δ) := by
  obtain ⟨u,b,t⟩ := h.state_bets
  exact ⟨fun i => bet (u i),b,fun M => t M⟩

/-- Exact comparison requires only the signs of these optimal
values. A positive value witnesses failure of a common simulator. -/
theorem Complete.state_tests_iff (h : K.Complete) :
    ∃ u : X → X → Bool → ℝ, (∀ i, K.optimum (u i) = 0) ∧
      ∀ {A : Type*} [Fintype A] (M : Channel X A ℝ),
        K.BlackwellDominates M ↔ ∀ i, M.optimum (u i) ≤ 0 := by
  obtain ⟨u,b,t⟩ := h.state_tests
  refine ⟨u,b,fun M => ⟨fun a i => ?_,fun a => ?_⟩⟩
  · simpa [b] using (simulates_zero.mpr a).optimum_le (u i)
  simpa only [mul_zero,simulates_zero] using t M le_rfl a

end Rati.Learning.Channel
