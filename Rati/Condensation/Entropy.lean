/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Information

/-!
# Shannon information on a finite support

Use arbitrary labels. Only contexts require enumeration, so a record can
itself be a set, a dependent tuple, or a function. Positivity makes recovery
pointwise on the chosen support. Entropies use natural logarithms.
-/

noncomputable section
open Rati.Learning

namespace Rati.Condensation

/-- A finite probability space presented on its positive support. -/
structure Law (E : Type) [Fintype E] where
  p : ProbDist E ℝ
  pos : ∀ w, 0 < p w

namespace Law

variable {E F X Y Z : Type} [Fintype E] [Fintype F] (μ : Law E)

open Classical in
def mass (f : E → X) (a : X) : ℝ := ∑ w, if f w = a then μ.p w else 0

def H (f : E → X) : ℝ := ∑ w, μ.p w * (-Real.log (μ.mass f (f w)))

theorem mass_nonneg (f : E → X) (a : X) : 0 ≤ μ.mass f a :=
  Finset.sum_nonneg fun w _ => by split <;> simp [μ.p.nonneg]

theorem mass_pos (f : E → X) (x : E) : 0 < μ.mass f (f x) := by
  apply Finset.sum_pos'
  · intro w _
    split <;> simp [μ.p.nonneg]
  · exact ⟨x, Finset.mem_univ _, by simp [μ.pos]⟩

theorem mass_pos_iff (f : E → X) (a : X) : 0 < μ.mass f a ↔ ∃ w, f w = a := by
  constructor
  · intro h
    by_contra! no
    simp [mass, no] at h
  · rintro ⟨x, rfl⟩
    exact μ.mass_pos f x

/-- Agreement with the channel library on finite alphabets. -/
theorem entropy_map [Fintype X] [DecidableEq X] (f : E → X) :
    entropy (μ.p.map f) = μ.H f := by
  have hm : ∀ a, μ.p.map f a = μ.mass f a := by
    intro a
    simp only [ProbDist.map_apply, mass]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : f w = a <;> simp [h]
  unfold H
  rw [← ProbDist.expect, ← ProbDist.expect_map f μ.p (fun a => -Real.log (μ.mass f a))]
  simp only [entropy, ProbDist.expect, hm, Real.negMulLog, mul_neg, neg_mul]

theorem H_congr {f : E → X} {g : E → Y} (h : ∀ x y, f x = f y ↔ g x = g y) :
    μ.H f = μ.H g := by
  classical
  unfold H mass
  simp_rw [h]

theorem H_const (x : X) : μ.H (fun _ => x) = 0 := by
  simp [H, mass, μ.p.sum_eq_one]

/-- Entropy decreases under forgetting. Equal entropy forces recovery. -/
theorem H_mono {f : E → X} {g : E → Y} (h : Function.FactorsThrough f g) :
    μ.H f ≤ μ.H g := by
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (μ.p.nonneg w)
  apply neg_le_neg
  apply Real.log_le_log (μ.mass_pos g w)
  apply Finset.sum_le_sum
  intro v _
  by_cases he : g v = g w
  · simp [he, h he]
  · simp only [ite_eq_right he]
    split <;> simp [μ.p.nonneg]

theorem H_eq_iff {f : E → X} {g : E → Y} (h : Function.FactorsThrough f g) :
    μ.H f = μ.H g ↔ Function.FactorsThrough g f := by
  classical
  refine ⟨fun he => ?_, fun rev => le_antisymm (μ.H_mono h) (μ.H_mono rev)⟩
  intro x y hxy
  by_contra hne
  have cmp (w v : E) : (if g v = g w then μ.p v else 0) ≤
      (if f v = f w then μ.p v else 0) := by
    by_cases hv : g v = g w
    · simp [hv, h hv]
    · simp only [ite_eq_right hv]
      split <;> simp [μ.p.nonneg]
  have strict : μ.mass g (g y) < μ.mass f (f y) :=
    Finset.sum_lt_sum (fun v _ => cmp y v)
      ⟨x, Finset.mem_univ _, by simp [hne, hxy, μ.pos]⟩
  apply he.not_lt
  apply Finset.sum_lt_sum
  · intro w _
    exact mul_le_mul_of_nonneg_left (neg_le_neg
      (Real.log_le_log (μ.mass_pos g w) (Finset.sum_le_sum (fun v _ => cmp w v)))) (μ.p.nonneg w)
  · exact ⟨y, Finset.mem_univ _, mul_lt_mul_of_pos_left
      (neg_lt_neg (Real.log_lt_log (μ.mass_pos g y) strict)) (μ.pos y)⟩

open Classical in
/-- Group a sum by the realized labels, without a finite ambient alphabet. -/
theorem group (f : E → X) (k : X → ℝ) :
    (∑ a ∈ Finset.univ.image f, μ.mass f a * k a) = ∑ w, μ.p w * k (f w) := by
  simp only [mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [ite_mul]

/-- Unused letters in a joint alphabet contribute zero. -/
theorem group_on (f : E → X) (s : Finset X) (covers : ∀ w, f w ∈ s) (k : X → ℝ) :
    (∑ a ∈ s, μ.mass f a * k a) = ∑ w, μ.p w * k (f w) := by
  classical
  rw [← μ.group f k]
  symm
  apply Finset.sum_subset
  · intro a ha
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
    exact covers w
  · intro a _ ha
    have no : ∀ w, f w ≠ a := fun w he => ha (he ▸ Finset.mem_image_of_mem f (Finset.mem_univ w))
    simp [mass, no]

/-- A map of finite probability spaces, specified by its pushforward. -/
def Push (ν : Law F) (π : E → F) : Prop := ∀ a, μ.mass π a = ν.p a

variable {μ} {ν : Law F} {π : E → F}

theorem Push.surjective (h : μ.Push ν π) : Function.Surjective π :=
  fun a => (μ.mass_pos_iff π a).mp ((h a).symm ▸ ν.pos a)

theorem Push.expect (h : μ.Push ν π) (k : F → ℝ) :
    (∑ w, μ.p w * k (π w)) = ∑ a, ν.p a * k a := by
  rw [← μ.group_on π Finset.univ (fun _ => Finset.mem_univ _) k]
  simp_rw [show ∀ a, μ.mass π a = ν.p a from h]

theorem Push.mass (h : μ.Push ν π) (f : F → X) (a : X) :
    μ.mass (f ∘ π) a = ν.mass f a := by
  classical
  simpa [Law.mass, mul_ite] using h.expect (fun w => if f w = a then 1 else 0)

theorem Push.H (h : μ.Push ν π) (f : F → X) : μ.H (f ∘ π) = ν.H f := by
  simp only [Law.H, h.mass, Function.comp_apply]
  exact h.expect (fun w => -Real.log (ν.mass f (f w)))

theorem push_id (μ : Law E) : μ.Push μ id := by
  classical
  intro a
  simp [Law.mass]

end Law
end Rati.Condensation
