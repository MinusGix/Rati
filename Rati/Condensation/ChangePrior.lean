/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordEntropy
import Rati.Learning.Minimax

/-!
# Change a marginal law while retaining every conditional law

The relative entropy between the two finite joint distributions is
exactly the relative entropy of the old and new marginals.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E F X : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F} {f : E → F}

namespace Push

variable (h : μ.Push ν f) (ρ : Law F)

def replace : Law E where
  p := {
    prob := fun w => μ.p w * (ρ.p (f w) / ν.p (f w))
    nonneg := fun w => mul_nonneg (μ.pos w).le (div_nonneg (ρ.pos _).le (ν.pos _).le)
    sum_eq_one := by
      rw [h.expect (fun a => ρ.p a / ν.p a)]
      refine Eq.trans (Finset.sum_congr rfl ?_) ρ.p.sum_eq_one
      exact fun a _ => mul_div_cancel₀ _ (ν.pos a).ne' }
  pos w := mul_pos (μ.pos w) (div_pos (ρ.pos _) (ν.pos _))

theorem replace_apply (w) :
    (h.replace ρ).p w = μ.p w * (ρ.p (f w) / ν.p (f w)) := rfl

theorem replace_mass (x : E → X) (a : X) (z : F) (t : ∀ w, x w = a → f w = z) :
    (h.replace ρ).mass x a = μ.mass x a * (ρ.p z / ν.p z) := by
  rw [Law.mass,Law.mass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  split
  · rename_i eq
    rw [replace_apply,t w eq]
  rw [zero_mul]

theorem replaced : (h.replace ρ).Push ρ f := by
  intro a
  rw [replace_mass h ρ f a a (fun _ e => e),h,mul_div_cancel₀ _ (ν.pos a).ne']

theorem divergence : klDiv μ.p (h.replace ρ).p = klDiv ν.p ρ.p := by
  refine Eq.trans ?_ (h.expect (fun a => log (ν.p a / ρ.p a)))
  apply Finset.sum_congr rfl
  intro w _
  rw [replace_apply]
  have hμ := μ.pos w
  have hν := ν.pos (f w)
  have hρ := ρ.pos (f w)
  rw [show μ.p w / (μ.p w * (ρ.p (f w) / ν.p (f w))) = ν.p (f w) / ρ.p (f w) by
    field_simp]

/-- Sampling N observations gives the same testing obstruction as
observing just N copies of the changed marginal. -/
theorem testing (N : ℕ) (g : (Fin N → E) → ℝ) (hg : ∀ w, g w ∈ Icc (0 : ℝ) 1) :
    |(μ.iid N).p.expect g - ((h.replace ρ).iid N).p.expect g| ≤
      √(N * klDiv ν.p ρ.p / 2) := by
  have ac : AbsCont μ.p (h.replace ρ).p := fun w _ => ((h.replace ρ).pos w).ne'
  have le := tvDist_le_sqrt_klDiv _ _ (ac.iid N)
  rw [klDiv_iid ac,divergence] at le
  refine le_trans ?_ le
  exact abs_expect_sub_le_tvDist _ _ g (fun w => (hg w).1) (fun w => (hg w).2)

open Classical in
/-- The conditional sampler does not depend on the new prior. -/
def conditional : Channel F E ℝ where
  kernel z := {
    prob w := if f w = z then μ.p w / ν.p z else 0
    nonneg w := by
      split
      · exact div_nonneg (μ.pos _).le (ν.pos _).le
      exact le_rfl
    sum_eq_one := by
      have a := h z
      rw [Law.mass] at a
      have r := (congrArg (· / ν.p z) a).trans (div_self (ν.pos z).ne')
      simpa [Finset.sum_div,ite_div] using r }

variable {Θ : Type} (prior : Θ → Law F)

/-- Changing a marginal before a fixed conditional draw forms a
statistical experiment indexed by the new prior. -/
def family : Channel Θ E ℝ := ⟨fun t => (h.replace (prior t)).p⟩

theorem equivalent :
    (h.family prior).BlackwellDominates (⟨fun t => (prior t).p⟩ : Channel Θ F ℝ) ∧
    (⟨fun t => (prior t).p⟩ : Channel Θ F ℝ).BlackwellDominates (h.family prior) := by
  classical
  constructor
  · refine ⟨Channel.ofDet f,?_⟩
    ext t z
    have p := h.replaced (prior t) z
    simpa [Law.mass,Channel.comp_apply,Channel.ofDet_apply,family,eq_comm] using p
  refine ⟨h.conditional,?_⟩
  ext t w
  rw [Channel.comp_apply,Finset.sum_eq_single (f w)]
  · change (prior t).p (f w) * h.conditional (f w) w = (h.replace (prior t)).p w
    simp [conditional,replace_apply]
    ring
  · intro i _ ne
    simp [conditional,Ne.symm ne]
  simp

theorem replace_iid (N : ℕ) :
    ((h.replace ρ).iid N).p = ((h.iid N).replace (ρ.iid N)).p := by
  ext w
  simp only [iid_apply,replace_apply,word,Finset.prod_mul_distrib,Finset.prod_div_distrib]

theorem family_iid (N : ℕ) :
    (h.family prior).iid N = (h.iid N).family (fun t => (prior t).iid N) := by
  ext t w
  exact congrArg (fun z => z w) (h.replace_iid (prior t) N)

end Push

end Rati.Condensation.Law
