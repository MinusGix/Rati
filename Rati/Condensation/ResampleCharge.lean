/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Resample

/-!
# The cost of adding a fresh draw within each state

A second seed changes the underlying point while preserving its
state. Its extra conditional surprise cancels the corresponding
change of reference probability in the information density.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E T Q X U V : Type} [Fintype E] [Fintype U] [Fintype V]
    {μ : Law E} {κ : Law U} {τ : Law V} {t : E → T} {q : E → Q}
    {f : E → U → E} {g : E → V → E}

theorem prod_expect (κ : Law U) (τ : Law V) (a : U × V → ℝ) :
    (κ.prod τ).p.expect a = κ.p.expect (fun u => τ.p.expect (fun v => a (u,v))) := by
  simp only [ProbDist.expect,Fintype.sum_prod_type,prod_apply,Finset.mul_sum,mul_assoc]

namespace Resample
variable {x : E → X} (h : Resample μ x τ g)

include h in
theorem joint (a : U → E) (b : U → Q) (κ : Law U) (u : U) (v : V) :
    (κ.prod τ).mass (fun w => (g (a w.1) w.2,b w.1)) (g (a u) v,b u) =
      κ.mass (fun i => (x (a i),b i)) (x (a u),b u) * τ.mass (g (a u)) (g (a u) v) := by
  classical
  rw [mass,Fintype.sum_prod_type,mass,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases c : b i = b u
  · by_cases d : x (a i) = x (a u)
    · have same : τ.mass (g (a i)) = τ.mass (g (a u)) := by
        exact (h _ id).trans ((congrArg (μ.posterior id x) d).trans (h _ id).symm)
      rw [← same,mass,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases e : g (a i) j = g (a u) v <;> simp [prod_apply,c,d,e]
    have e (j) : g (a i) j ≠ g (a u) v := fun k =>
      d ((h.same _ j).symm.trans ((congrArg x k).trans (h.same _ v)))
    simp [e,d]
  simp [c]

include h in
theorem information (a : U → E) (b : U → Q) (κ : Law U) (w : U × V) :
    -log (μ.p (g (a w.1) w.2)) -
      (κ.prod τ).charge (fun i => g (a i.1) i.2) (b ∘ Prod.fst) w =
    -log (μ.mass x (x (a w.1))) - κ.charge (x ∘ a) b w.1 := by
  have c := (κ.prod_fst τ).mass b (b w.1)
  have e := h.joint a b κ w.1 w.2
  have d := τ.mass_pos (g (a w.1)) w.2
  have j := congrArg log e
  rw [log_mul (κ.mass_pos (fun i => (x (a i),b i)) w.1).ne' d.ne',h.at_point,h.same,
    log_div (μ.pos _).ne' (μ.mass_pos _ _).ne'] at j
  simp only [Law.charge,Function.comp_apply,c]
  linarith only [j]

end Resample

theorem Resample.push (h : Resample μ t κ f) :
    (μ.prod κ).Push μ (fun w => f w.1 w.2) := by
  have a : (μ.prod κ).SameLaw (fun w => f w.1 w.2) μ id :=
    SameLaw.of_expect fun g => (prod_expect μ κ _).trans (h.stationary g)
  exact fun w => (a w).trans (μ.push_id w)

/-- Given the original point, a fresh draw has exactly the uncertainty
of conditioning on the visible value alone. -/
theorem Resample.given (h : Resample μ t κ f) (q : E → Q) :
    (μ.prod κ).given (fun w => q (f w.1 w.2)) Prod.fst = μ.given q t := by
  rw [prod_given_fst]
  refine Eq.trans ?_ (μ.posterior_entropy id t q)
  exact μ.p.expect_congr fun y => (Weighted.entropy_eq
    (ρ := κ) (e := f y) (fun u => congrFun (h y id) u) q).symm

end Rati.Condensation.Law
