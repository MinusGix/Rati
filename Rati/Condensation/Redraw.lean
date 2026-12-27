/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Disintegrate

/-!
# Conditional information loss is the cost of a specific simulation
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

variable {X F S T : Type} [Fintype X] [Fintype F] [Fintype S] [Fintype T]
  {μ : Law X} {ν : Law F} {p : F → X} (h : ν.Push μ p) (s : F → S) (f : S → T)

/-- Simulate the original signal by redrawing it conditional on
the coarser value. The simulator has no access to the state. -/
def redraw := (ν.disintegrate s (f ∘ s)).comp (h.observe (f ∘ s))

theorem redraw_mass (x : X) (b : S) :
    μ.p x * h.redraw s f x b = ν.mass s b * ν.posterior p (f ∘ s) (f b) x := by
  classical
  rw [redraw,Channel.comp_apply,Finset.mul_sum]
  have a (i : T) :
      μ.p x * (h.observe (f ∘ s) x i * ν.disintegrate s (f ∘ s) i b) =
        if f b = i then ν.mass s b * ν.posterior p (f ∘ s) i x else 0 := by
    rw [← mul_assoc,h.observe_mass,← posterior_weight,mul_right_comm,disintegrate_map,ite_mul,
      zero_mul]
  simp_rw [a]
  simp

theorem redraw_ac (x : X) : AbsCont (h.observe s x) (h.redraw s f x) := by
  intro b ne
  have e := h.observe_mass s x b
  have g := (mul_pos (μ.pos x) (((h.observe s x).nonneg b).lt_of_ne ne.symm)).trans_eq e
  obtain ⟨a,w⟩ := (ν.mass_pos_iff _ _).mp g
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
  intro z
  have r := h.redraw_mass s f (p a) (s a)
  rw [z,mul_zero] at r
  exact (mul_pos (ν.mass_pos _ a) (ν.posterior_pos p (f ∘ s) a)).ne r

/-- Average relative entropy of the simulator, in nats. -/
theorem redraw_kl :
    (∑ x, μ.p x * klDiv (h.observe s x) (h.redraw s f x)) =
      ν.given p (f ∘ s) - ν.given p s := by
  let L (a : X × S) := log (h.observe s a.1 a.2 / h.redraw s f a.1 a.2)
  have g := ν.group_on (fun w => (p w,s w)) Finset.univ (fun _ => Finset.mem_univ _) L
  rw [Fintype.sum_prod_type] at g
  simp only [klDiv,Finset.mul_sum,← mul_assoc,h.observe_mass]
  refine g.trans ?_
  rw [given_log,given_log,← ProbDist.expect_sub]
  refine ν.p.expect_congr ?_
  intro a
  change log (h.observe s (p a) (s a) / h.redraw s f (p a) (s a)) = _
  rw [← mul_div_mul_left _ _ (μ.pos _).ne',h.observe_mass,h.redraw_mass,← posterior_weight,
    mul_div_mul_left _ _ (ν.mass_pos _ a).ne',
    ← show (f ∘ s) a = f (s a) from rfl,
    Real.log_div (ν.posterior_pos p s a).ne' (ν.posterior_pos p (f ∘ s) a).ne']
  ring

/-- Every state has small total variation error when the lost
conditional information is small. Rarer states cost more. -/
theorem redraw_bound (x : X) :
    2 * μ.p x * tvDist (h.observe s x) (h.redraw s f x) ^ 2 ≤
      ν.given p (f ∘ s) - ν.given p s := by
  rw [← h.redraw_kl]
  refine le_trans ?_ (Finset.single_le_sum
    (fun z _ => mul_nonneg (μ.p.nonneg z) (klDiv_nonneg (h.redraw_ac s f z)))
    (Finset.mem_univ x))
  have a := tvDist_le_sqrt_klDiv _ _ (h.redraw_ac s f x)
  have b := (sq_le_sq₀ (tvDist_nonneg _ _) (sqrt_nonneg _)).mpr a
  rw [sq_sqrt (div_nonneg (klDiv_nonneg (h.redraw_ac s f x)) zero_le_two)] at b
  linarith only [mul_le_mul_of_nonneg_left b (μ.p.nonneg x)]

theorem simulates_of_given {ε : ℝ} (e : 0 ≤ ε)
    (b : ∀ x, ν.given p (f ∘ s) - ν.given p s ≤ 2 * μ.p x * ε ^ 2) :
    (h.observe (f ∘ s)).Simulates (h.observe s) ε := by
  refine ⟨ν.disintegrate s (f ∘ s),fun x => ?_⟩
  exact (sq_le_sq₀ (tvDist_nonneg _ _) e).mp
    (le_of_mul_le_mul_left ((h.redraw_bound s f x).trans (b x)) (mul_pos zero_lt_two (μ.pos x)))

end Rati.Condensation.Law.Push
