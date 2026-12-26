/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCharge
import Rati.Condensation.ParityPriority

/-!
# Thinning either mark

For fixed noise and the other mark, decreasing a bias cannot lower the
joint cost below the cheaper of the original rule and disabling that mark.
Represent the new mark law as a mixture. Conditional charges give a
supporting affine function for the joint cost along the mixture.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Rati.Learning

variable {E X Y S : Type} [Fintype E]

private theorem thinning (μ ν : Law E) (g : E → E) (s : E → S) (x : E → X) (y : E → Y)
    (mix : ∀ f, min (ν.p.expect f) (ν.p.expect (f ∘ g)) ≤ μ.p.expect f)
    (fixed : μ.H y = ν.H y) (read : Function.FactorsThrough (x ∘ g) x) (keep : y ∘ g = y) :
    min (ν.given s x + ν.given s y - ν.H s)
      (ν.given (s ∘ g) x + ν.given (s ∘ g) y - ν.H (s ∘ g)) ≤
      μ.given s x + μ.given s y - μ.H s := by
  let f := fun w => μ.charge s x w + μ.charge y s w
  have first : ν.given s x + ν.given y s ≤ ν.p.expect f := by
    unfold f
    rw [ProbDist.expect_add]
    exact add_le_add (μ.given_le_charge ν id s x) (μ.given_le_charge ν id y s)
  have last : ν.given (s ∘ g) x + ν.given y (s ∘ g) ≤ ν.p.expect (f ∘ g) := by
    have a := (ν.given_le (s ∘ g) read).trans (μ.given_le_charge ν g s x)
    have b := μ.given_le_charge ν g y s
    rw [keep] at b
    simp only [f, Function.comp_def, ProbDist.expect_add]
    exact add_le_add a b
  have step := (min_le_min first last).trans (mix f)
  unfold f at step
  rw [ProbDist.expect_add, μ.expect_charge, μ.expect_charge] at step
  rw [min_le_iff] at step ⊢
  rcases step with low | low
  · left
    linarith only [fixed, low, μ.given_swap s y, ν.given_swap s y]
  · right
    linarith only [fixed, low, μ.given_swap s y, ν.given_swap (s ∘ g) y]

private theorem blend {x a b q t : ℝ} (pos : 0 < t) (lo : 0 ≤ q) (hi : q ≤ t)
    (eq : t * x = q * a + (t - q) * b) : min a b ≤ x := by
  apply le_of_mul_le_mul_left _ pos
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left (min_le_left a b) lo,
    mul_le_mul_of_nonneg_left (min_le_right a b) (sub_nonneg.mpr hi)]

variable (n : Noise) {q t : ℝ}

private theorem raw_joint {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V)
    (u : U → Bool) (v : V → Bool) :
    let ρ := law n μ ν
    ρ.given (priority u v) Prod.fst + ρ.given (priority u v) Prod.snd - ρ.H (priority u v) =
      joint n.p (μ.mass u true) (ν.mass v true) - (log 2 - binEntropy n.p) := by
  let ρ := law n μ ν
  let s := priority u v
  have a : ρ.given s Prod.fst = ρ.given s (obs false) :=
    le_antisymm (ρ.given_le s (fun _ _ e => congrArg Sum.inl e))
      (ρ.given_le s (fun _ _ e => Sum.inl.inj e))
  have b : ρ.given s Prod.snd = ρ.given s (obs true) :=
    le_antisymm (ρ.given_le s (fun _ _ e => congrArg Sum.inr e))
      (ρ.given_le s (fun _ _ e => Sum.inr.inj e))
  dsimp only [s,ρ] at a b ⊢
  rw [a, b, given_left, given_right, H_eq, joint]
  ring

theorem thin_left (ν : Law Bool) (v : Bool → Bool) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (h : q ∈ Set.Icc (0 : ℝ) t) :
    min (joint n.p t (ν.mass v true)) (joint n.p 0 (ν.mass v true)) ≤
    joint n.p q (ν.mass v true) := by
  rcases h.1.eq_or_lt with eq | pos
  · rw [← eq]
    exact min_le_right _ _
  let a := coin t ht.1 ht.2
  let b := coin q pos (h.2.trans_lt ht.2)
  let g := fun w : World Bool Bool => ((w.1.1,false),w.2)
  have mix (f : World Bool Bool → ℝ) :
      min ((law n a ν).p.expect f) ((law n a ν).p.expect (f ∘ g)) ≤ (law n b ν).p.expect f := by
    apply blend ht.1 pos.le h.2
    simp only [ProbDist.expect, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, law_apply, Function.comp_apply, g, a, b, coin, ↓reduceIte,
      Bool.false_eq_true]
    ring
  have fixed : (law n b ν).H Prod.snd = (law n a ν).H Prod.snd := by
    simp only [Law.H_sum, right_mass]
  have le := thinning (law n b ν) (law n a ν) g (priority id v) Prod.fst Prod.snd mix fixed
    (fun _ _ eq => by simp [g, eq]) rfl
  rw [show priority id v ∘ g = priority (fun _ => false) v by rfl,
    raw_joint, raw_joint, raw_joint, a.push_id, b.push_id,
    show a.mass (fun _ => false) true = 0 by simp [Law.mass]] at le
  rw [min_le_iff] at le ⊢
  exact le.imp (fun u => (sub_le_sub_iff_right _).mp u) (fun u => (sub_le_sub_iff_right _).mp u)

theorem thin_right (μ : Law Bool) (u : Bool → Bool) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (h : q ∈ Set.Icc (0 : ℝ) t) :
    min (joint n.p (μ.mass u true) t) (joint n.p (μ.mass u true) 0) ≤
    joint n.p (μ.mass u true) q := by
  rcases h.1.eq_or_lt with eq | pos
  · rw [← eq]
    exact min_le_right _ _
  let a := coin t ht.1 ht.2
  let b := coin q pos (h.2.trans_lt ht.2)
  let g := fun w : World Bool Bool => (w.1,(w.2.1,false))
  have mix (f : World Bool Bool → ℝ) :
      min ((law n μ a).p.expect f) ((law n μ a).p.expect (f ∘ g)) ≤ (law n μ b).p.expect f := by
    apply blend ht.1 pos.le h.2
    simp only [ProbDist.expect, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, law_apply, Function.comp_apply, g, a, b, coin, ↓reduceIte,
      Bool.false_eq_true]
    ring
  have fixed : (law n μ b).H Prod.fst = (law n μ a).H Prod.fst := by
    simp only [Law.H_sum, left_mass]
  have le := thinning (law n μ b) (law n μ a) g (priority u id) Prod.snd Prod.fst mix fixed
    (fun _ _ eq => by simp [g, eq]) rfl
  have swapped (ν : Law Bool) (v : Bool → Bool) :
      (law n μ ν).given (priority u v) Prod.snd + (law n μ ν).given (priority u v) Prod.fst -
        (law n μ ν).H (priority u v) =
        joint n.p (μ.mass u true) (ν.mass v true) - (log 2 - binEntropy n.p) := by
    rw [add_comm]
    exact raw_joint n μ ν u v
  rw [show priority u id ∘ g = priority u (fun _ => false) by rfl,
    swapped, swapped, swapped, a.push_id, b.push_id,
    show a.mass (fun _ => false) true = 0 by simp [Law.mass]] at le
  rw [min_le_iff] at le ⊢
  exact le.imp (fun w => (sub_le_sub_iff_right _).mp w) (fun w => (sub_le_sub_iff_right _).mp w)

end Rati.Condensation.NoisyParity.Masks.Priority
