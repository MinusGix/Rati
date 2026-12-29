/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.PosteriorSimplex
import Rati.Condensation.ConditionalCharge

/-!
# When two conditional surprise tables differ by a constant

The conditioning values have the same support. A constant
difference of surprise would rescale every probability by the
same factor, and normalization forces the factor to be one.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

variable {E X S : Type} [Fintype E] (μ : Law E) (x : E → X) (s : E → S)

theorem charge_log (a : E) : μ.charge x s a = -log (μ.posterior x s (s a) (x a)) := by
  rw [charge,posterior,log_div (μ.mass_pos (fun w => (x w,s w)) a).ne' (μ.mass_pos s a).ne',
    neg_sub]

open Classical in
theorem posterior_total (v : E) :
    ∑ b ∈ Finset.univ.image x, μ.posterior x s (s v) b = 1 := by
  obtain ⟨A,_,ρ,e,_,eq⟩ := μ.slice_at s v
  rw [eq]
  have cov (a : A) : (x ∘ e) a ∈ Finset.univ.image x :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simpa only [mul_one,ρ.p.sum_eq_one] using ρ.group_on _ _ cov (fun _ => 1)

theorem posterior_of_offset (u v : E) (c : ℝ)
    (same : ∀ a : X, (∃ w, s w = s u ∧ x w = a) ↔ ∃ w, s w = s v ∧ x w = a)
    (fixed : ∀ a b, s a = s u → s b = s v → x a = x b →
      μ.charge x s a - μ.charge x s b = c) :
    μ.posterior x s (s u) = μ.posterior x s (s v) := by
  classical
  have rel (i : X) : μ.posterior x s (s v) i = exp c * μ.posterior x s (s u) i := by
    by_cases hit : ∃ w, s w = s u ∧ x w = i
    · obtain ⟨b,k,l⟩ := (same i).mp hit
      obtain ⟨a,h,rfl⟩ := hit
      have e := fixed a b h k l.symm
      have p := μ.posterior_pos x s a
      have q := μ.posterior_pos x s b
      rw [charge_log,charge_log,h,k,l,neg_sub_neg] at e
      rw [h] at p
      rw [k,l] at q
      rw [← e,exp_sub,exp_log p,exp_log q,div_mul_cancel₀ _ p.ne']
    have no (a : E) (t : ¬∃ w, s w = s a ∧ x w = i) : μ.posterior x s (s a) i = 0 :=
      le_antisymm (not_lt.mp (fun j => t (μ.posterior_hit x s a i j)))
        (μ.posterior_nonneg _ _ _ _)
    rw [no u hit,no v (mt (same i).mpr hit),mul_zero]
  have z := μ.posterior_total x s v
  simp_rw [rel] at z
  rw [← Finset.mul_sum,μ.posterior_total,mul_one] at z
  exact funext fun i => by rw [rel,z,one_mul]

end Rati.Condensation.Law
