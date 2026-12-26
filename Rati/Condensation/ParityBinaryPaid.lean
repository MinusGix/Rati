/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMessageCosts
import Rati.Condensation.ParityBinaryArms
import Rati.Condensation.ParityOnset
import Rati.Condensation.TwoReaderSaturation
import Rati.Condensation.TwoReaderTension

/-!
# Optimal common binary announcements on arbitrary extensions

The cost of carrying both tests exactly fills the remaining singleton
budget. Testing the opposite bit costs less. All three messages have
the same joint excess.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool} {E S : Type} [Fintype E]
    {ρ : Law E} {proj : E → World Bool Bool} {s : E → S}
    {i : Report} {m : Mode} {b : Bool}

theorem turn_push (n : Noise) (μ : Law Bool) (b : Bool) :
    (law n μ μ).Push (law n μ μ) (turn b) := by
  cases b
  · exact (law n μ μ).push_id
  exact swap_push n μ μ

/-- The given order of readers sets the first and second costs. -/
theorem pull_costs (push : ρ.Push (law n μ μ) proj)
    (same : ∀ w z, s w = s z ↔ announce i m (turn b (proj w)) = announce i m (turn b (proj z))) :
    let q := μ.p i.2
    ρ.H s = Priority.entropy n.p q q + extra n.p q m ∧
    ρ.given s (obs b ∘ proj) = Priority.left n.p q q + extra n.p q m ∧
    ρ.given s (obs (!b) ∘ proj) = side n.p q := by
  have p := push.comp (turn_push n μ b)
  obtain ⟨h,l,r⟩ := message_costs n μ i m
  have a (w z : E) : (obs b ∘ proj) w = (obs b ∘ proj) z ↔
      (Prod.fst ∘ (turn b ∘ proj)) w = (Prod.fst ∘ (turn b ∘ proj)) z := by
    cases b <;> simp [obs,turn]
  have c (w z : E) : (obs (!b) ∘ proj) w = (obs (!b) ∘ proj) z ↔
      (Prod.snd ∘ (turn b ∘ proj)) w = (Prod.snd ∘ (turn b ∘ proj)) z := by
    cases b <;> simp [obs,turn]
  have e : ∀ w z, s w = s z ↔ (announce i m ∘ (turn b ∘ proj)) w =
      (announce i m ∘ (turn b ∘ proj)) z := same
  refine ⟨(ρ.H_congr e).trans ((p.H _).trans h),?_,?_⟩
  · refine Eq.trans ?_ ((p.given _ _).trans l)
    exact congrArg₂ (· - ·) (ρ.H_congr (by intro w z; simp only [Prod.mk.injEq,e,a])) (ρ.H_congr a)
  refine Eq.trans ?_ ((p.given _ _).trans r)
  exact congrArg₂ (· - ·) (ρ.H_congr (by intro w z; simp only [Prod.mk.injEq,e,c])) (ρ.H_congr c)

theorem both_cost (p q : ℝ) : Priority.left p q q + extra p q .both = side p q := by
  unfold Priority.left extra testRate side
  ring

theorem fits (high : crossing.p ≤ n.p) (m : Mode) :
    Priority.left n.p (bias n) (bias n) + extra n.p (bias n) m ≤ value n := by
  have z := (bias_mem n).1
  have d := bias_lt_noise high
  have pos := mul_pos n.pos z
  have a := mul_lt_mul_of_pos_right (show n.p < 1 - n.p by linarith [n.small]) z
  have u : (1 - n.p) * bias n ≤ 2⁻¹ := by linarith only [n.small,d,pos]
  rw [← side_bias,← both_cost]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (half_pos z).le
  cases m
  · rw [testRate,binEntropy_zero,testRate]
    exact binEntropy_nonneg (pos.trans a).le (by linarith only [u])
  · exact le_rfl
  exact (binEntropy_strictMonoOn ⟨pos.le,a.le.trans u⟩ ⟨(pos.trans a).le,u⟩ a).le

theorem Form.saturated (push : ρ.Push (law n μ μ) proj) (high : crossing.p ≤ n.p)
    (g : Form n μ proj s) : Saturated ρ (fun i => obs i ∘ proj) s (value n) := by
  obtain ⟨i,face,m,b,same⟩ := g
  obtain ⟨h,l,r⟩ := pull_costs push same
  rw [face] at h l r
  have a := fits high m
  have e := joint_bias n high
  rw [Priority.joint] at e
  have j : info ρ (fun i => obs i ∘ proj) + ρ.given s (obs false ∘ proj) +
      ρ.given s (obs true ∘ proj) - ρ.H s = value n := by
    rw [info_reports push,h]
    cases b <;> simp only [Bool.not_false,Bool.not_true] at l r <;>
      rw [l,r] <;> linarith only [e]
  refine ⟨?_,Or.inr j⟩
  rw [objective,j,max_eq_right]
  rw [max_le_iff]
  cases b <;> simp only [Bool.not_false,Bool.not_true] at l r <;>
    rw [l,r,side_bias] <;> simp [a]

end Rati.Condensation.NoisyParity.Masks.Binary
