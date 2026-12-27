/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorMean
import Rati.Condensation.WordDensity
import Rati.Learning.Information

/-!
# Mutual information for a realized observation

The information used in the learning library and the entropy
difference used for condensation agree, including at unused
outputs. Projecting the source averages the rows of the channel.
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

variable {E Z G F B X D : Type} [Fintype E] [Fintype Z] [Fintype G] [Fintype F] [Fintype D]
    {μ : Law E} {ρ : Law Z} {ω : Law G} {ν : Law F}
    {r : Z → E} {u : G → Z} {t : G → D} {x : Bool → E → X} {v : ℝ}

theorem observe_row (h : ω.Push ρ u) (t : G → D) (z : Z) (d : D) :
    h.observe t z d = ω.posterior t u z d := by
  rw [observe_apply,posterior,h z]
  exact congrArg (· / ρ.p z) (mass_congr fun _ => by simp [and_comm])

theorem observe_projection (h : ω.Push ρ u) (p : ρ.Push μ r) (t : G → D) :
    (h.comp p).observe t = (h.observe t).comp p.conditional := by
  classical
  ext e d
  rw [observe_apply,Channel.comp_apply]
  have k (z) : p.conditional e z * h.observe t z d =
      (if r z = e then ω.mass (fun a => (u a,t a)) (z,d) else 0) / μ.p e := by
    by_cases l : r z = e <;> simp [conditional,l,div_mul_eq_mul_div,h.observe_mass]
  simp_rw [k]
  rw [← Finset.sum_div]
  apply congrArg (· / μ.p e)
  have eq (z : Z) : (if r z = e then ω.mass (fun a => (u a,t a)) (z,d) else 0) =
      ∑ a, if r z = e ∧ (u a,t a) = (z,d) then ω.p a else 0 := by
    by_cases c : r z = e <;> simp [c,Law.mass]
  simp_rw [eq]
  rw [Finset.sum_comm,Law.mass]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (u a)]
  · by_cases l : r (u a) = e <;> simp [l]
  · intro z _ b
    simp [Ne.symm b]
  simp

theorem condEntropy_observe (h : ω.Push ρ u) (t : G → D) :
    condEntropy ρ.p (h.observe t) = ω.given u t := by
  let f := fun z : Z × D => -log (ω.posterior u t z.2 z.1)
  have g := ω.group_on (fun v => (u v,t v)) _ (fun _ => Finset.mem_univ _) f
  rw [Fintype.sum_prod_type] at g
  rw [ω.given_log]
  refine Eq.trans ?_ g
  simp only [condEntropy,h.marginal,h.observe_mass,f,posterior,mul_neg,Finset.sum_neg_distrib]

theorem mutualInfo_observe (h : ω.Push ρ u) (t : G → D) :
    mutualInfo ρ.p (h.observe t) = ω.H t - ω.given t u := by
  have a : entropy ρ.p = ρ.H id := by
    have e : ρ.mass id = ρ.p.prob := funext ρ.push_id
    simp [entropy,Law.H,e,negMulLog,mul_neg,neg_mul]
  have b : ω.H u = ρ.H id := h.H id
  rw [mutualInfo,h.condEntropy_observe,a]
  linarith only [ω.given_swap u t,b]

end Rati.Condensation.Law.Push
