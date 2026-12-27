/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelEntry

/-!
# Keeping just one bit slice of each exceptional label
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {a b x y u v c d t : ℝ} (n : Noise)

/-- A positive homogeneous, coordinatewise monotone function on pairs
of nonnegative masses. Examples include weighted Bayes risks and the
information contributed by a rectangle with the other side fixed. -/
def IncreasingHomogeneous (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃a b x y t : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ t → t*a ≤ x → t*b ≤ y → t*F a b ≤ F x y

theorem IncreasingHomogeneous.nonneg {F : ℝ → ℝ → ℝ} (h : IncreasingHomogeneous F)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ F x y := by
  simpa using h (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    (by simpa using hx) (by simpa using hy)

theorem IncreasingHomogeneous.swap {F : ℝ → ℝ → ℝ} (h : IncreasingHomogeneous F) :
    IncreasingHomogeneous (fun a b => F b a) :=
  fun _ _ _ _ _ ha hb ht u v => h hb ha ht v u

/-- When the second label has the lower zero-to-one ratio, keep
its ones as a pure announcement and let its zeros join silence.
The new silence can be apportioned between the two old columns. -/
theorem IncreasingHomogeneous.absorb {F : ℝ → ℝ → ℝ} (h : IncreasingHomogeneous F)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (rat : a * y ≤ b * x) :
    F (x+a) y ≤ F x y + F a b := by
  rcases (add_nonneg hx ha).eq_or_lt with eq|pos
  · rw [show a = 0 by linarith only [hx,ha,eq],add_zero]
    exact le_add_of_nonneg_right (h.nonneg le_rfl hb)
  have step (u : ℝ) (hu : 0 ≤ u) (v : ℝ) (k : u*y ≤ v*(x+a)) :
      u / (x+a) * F (x+a) y ≤ F u v :=
    h pos.le hy (div_nonneg hu pos.le) (div_mul_cancel₀ _ pos.ne').le
      (by rw [div_mul_eq_mul_div]; exact (div_le_iff₀ pos).mpr k)
  have low := add_le_add (step x hx y (by nlinarith only [ha,hy]))
    (step a ha b (by nlinarith only [rat,ha,hb]))
  rwa [← add_mul,← add_div,div_self pos.ne',one_mul] at low

/-- Select the pure masses retained from one label. This choice
works simultaneously for every noise and every such function. -/
theorem choose_slice (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (xs : b ≤ x) (ys : a ≤ y) :
    ∃ u v : ℝ, (u = 0 ∨ u = a) ∧ (v = 0 ∨ v = b) ∧
      (∀ n : Noise, entry n.p (x+a-u) (y+b-v) + entry n.p u 0 + entry n.p v 0 ≤
        entry n.p x y + entry n.p a b) ∧
      (∀ F, IncreasingHomogeneous F → F (x+a-u) (y+b-v) ≤ F x y + F a b) := by
  rcases le_total (a*y) (b*x) with k|k
  · refine ⟨0,b,.inl rfl,.inr rfl,?_,?_⟩
    · intro n
      simpa only [sub_zero,add_sub_cancel_right,entry_zero,add_zero,entry_comm _ 0 b] using
        entry_move n xs hy ha hb
    intro F h
    simpa only [sub_zero,add_sub_cancel_right] using h.absorb hx hy ha hb k
  refine ⟨a,0,.inr rfl,.inl rfl,?_,?_⟩
  · intro n
    rw [add_sub_cancel_right,sub_zero,entry_zero,add_zero,entry_comm _ x (y+b),
      entry_comm _ x y,entry_comm _ a b,entry_comm _ a 0]
    exact entry_move n ys hx hb ha
  intro F h
  rw [add_sub_cancel_right,sub_zero]
  exact IncreasingHomogeneous.absorb h.swap hy hx hb ha k

end Rati.Condensation.NoisyParity.Masks.Parallel
