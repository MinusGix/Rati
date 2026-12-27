/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Tagged
import Rati.Learning.Deficiency

/-!
# A signed inverse for a complete observation
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {X Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel X Y ℝ)

/-- The vector of expectations indexed by the hidden state.
Completeness says exactly that this linear map is injective. -/
def means : (Y → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f x := (K x).expect f
  map_add' f g := by ext x; simp [ProbDist.expect,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by ext x; simp [ProbDist.expect,Finset.mul_sum,mul_left_comm]

@[simp] theorem means_apply (f : Y → ℝ) (x : X) : K.means f x = (K x).expect f := rfl

theorem complete_iff_injective : K.Complete ↔ Function.Injective K.means :=
  ⟨fun h u v e => funext (h u v (congrFun e)),fun h _ _ e => congrFun (h (funext e))⟩

/-- An inverse can recover a real function of the observation from
its expectations. In general this map does not preserve positivity. -/
structure Reconstruction where
  back : (X → ℝ) →ₗ[ℝ] (Y → ℝ)
  cancel : ∀ v, back (K.means v) = v

theorem complete_iff_reconstruction : K.Complete ↔ Nonempty K.Reconstruction := by
  rw [complete_iff_injective]
  constructor
  · intro h
    obtain ⟨r,g⟩ := K.means.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
    exact ⟨r,fun v => DFunLike.congr_fun g v⟩
  rintro ⟨r⟩
  exact (show Function.LeftInverse r.back K.means from r.cancel).injective

/-- Conditional probability of an arbitrary event in the output. -/
def event (S : Finset Y) (x : X) := ∑ y ∈ S, K x y

theorem event_means (S : Finset Y) [DecidableEq Y] :
    K.event S = K.means (fun y => if y ∈ S then 1 else 0) := by
  funext x
  simp [event,ProbDist.expect]

namespace Reconstruction

variable {K} (r : K.Reconstruction)

theorem one : r.back 1 = 1 := by
  have e : K.means 1 = 1 := by ext x; exact (K x).expect_const 1
  rw [← e,r.cancel]

/-- The first group of tests detects negative weights. The
second detects failure of the recovered weights to fit the
other states. There is one test per observation or state. -/
def test : Y ⊕ X → (X → ℝ) →ₗ[ℝ] ℝ
  | .inl y => -((LinearMap.proj y).comp r.back)
  | .inr x => (LinearMap.proj x).comp (LinearMap.id - K.means.comp r.back)

theorem test_left (y : Y) (f : X → ℝ) : r.test (.inl y) f = -(r.back f y) := rfl
theorem test_right (x : X) (f : X → ℝ) :
    r.test (.inr x) f = f x - (K x).expect (r.back f) := rfl

theorem test_event (i : Y ⊕ X) (S : Finset Y) : r.test i (K.event S) ≤ 0 := by
  classical
  cases i
  · rw [test_left,event_means,r.cancel,neg_nonpos]
    split <;> norm_num
  rw [test_right,event_means,r.cancel,means_apply,sub_self]

end Reconstruction

end Rati.Learning.Channel
