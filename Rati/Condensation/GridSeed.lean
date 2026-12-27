/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GridTuples
import Rati.Condensation.RationalSupply

/-!
# Paying for the seed out of the input word

The first block supplies the conditional moments. A second block
implements the dyadic table with fair bits isolated from every
inspected input. The two lengths add.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal BitMoments
variable {E : Type} [Fintype E] {μ : Law E} {σ : Law Bool}

theorem hidden_bits (h : μ.DrawsUniform 2) :
    ∃ L : ℕ, 0 < L ∧ ∀ b r : ℕ, 0 < r →
      ∃ f : (Fin (L * (r + b)) → E) → Fin b → Bool,
        IsolatedDraw μ ((uniformOn Bool).iid b) r f := by
  have p : HasDenominator (2 ^ 1) (uniformOn Bool).p := by
    exact fun d => ⟨1,by rw [uniformOn_uniform.value]; norm_num⟩
  obtain ⟨L,l,u⟩ := draw_supply_rate h (by decide) p
  refine ⟨L,l,fun b r c => ?_⟩
  obtain ⟨f,e⟩ := u (show 1 ≤ r+b by omega) le_rfl
  have k : b ≤ L * (r+b) := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ l)
  exact ⟨_, (separate_of_pairs e (r := r) (s := b) le_rfl).first k le_rfl⟩

/-- One deterministic sampling map simultaneously realizes every
requested joint marginal. The length depends only on the precision
budget, even when there are many more outputs than inputs. -/
theorem grid_sample (g : PowerGrid μ (σ.p true)) (h : μ.DrawsUniform 2) :
    ∃ L : ℕ, 0 < L ∧ ∀ {n r t : ℕ}, Budget σ n r t →
      ∃ f : (Fin (L*t) → E) → Fin n → Bool, SeparateTuples μ σ r r f := by
  obtain ⟨L,l,u⟩ := hidden_bits h
  obtain ⟨C,c,d⟩ := g
  refine ⟨C*6 + L*(1+C*6),by positivity,fun {n r t} v => ?_⟩
  have p := v.pos
  obtain ⟨m,w,x,z⟩ := d (6*t) (by positivity)
  obtain ⟨f,a⟩ := u (C*(6*t)) t p
  have b : (uniformOn Bool).IsUniform := uniformOn_uniform
  obtain ⟨q,e⟩ := v.combine (Nat.le_mul_of_pos_left (6*t) c)
    (b.iid _) (by simp) z (a.mono v.order)
  apply e.extend
  rw [show (C*6 + L*(1+C*6))*t = C*(6*t) + L*(t+C*(6*t)) by ring]
  exact Nat.add_le_add_right w _

end Rati.Condensation.TwoReader.Experiment
