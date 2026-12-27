/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordLayout
import Rati.Learning.Gains

/-!
# The exact decision value of concatenating two independent codes
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

open TwoReader Rati.Math

variable {E F G S T A : Type} [Fintype E] [Fintype F] [Fintype G]
    {μ : Law E} {ν : Law F} {ρ : Law G} {k l : ℕ} {z : F → Fin k → E} {r : G → Fin l → E}
    (h : ν.Push (μ.iid k) z) (g : ρ.Push (μ.iid l) r)

include h g in
theorem append_words : (ν.prod ρ).Push (μ.iid (k + l)) (Law.append E k l ∘ Prod.map z r) :=
  Push.comp (f := Prod.map z r) (fun a => by rw [prod_mass,h,g]; rfl) (μ.iid_append k l)

variable [NeZero k] [NeZero l] [Fintype S] [Fintype T]
  (s : F → S) (t : G → T) (u : E → A → ℝ)

theorem withIndex_total (a : S × Fin k → A) :
    k * (h.withIndex s).payoff u a =
      ν.p.expect (fun w => ∑ i, u (z w i) (a (s w,i)) / μ.p (z w i)) := by
  rw [withIndex,h.atPosition.observe_payoff]
  exact sampled_expect ν (fun w i => u (z w i) (a (s w,i)) / μ.p (z w i))

theorem append_payoff (a : (S × T) × Fin (k + l) → A) :
    (k + l:ℕ) * ((h.append_words g).withIndex (Prod.map s t)).payoff u a =
      ρ.p.expect (fun y => k * (h.withIndex s).payoff u
        (fun b => a ((b.1,t y),finSumFinEquiv (.inl b.2)))) +
      ν.p.expect (fun y => l * (g.withIndex t).payoff u
        (fun b => a ((s y,b.1),finSumFinEquiv (.inr b.2)))) := by
  simp_rw [withIndex_total]
  let f := fun (v : F × G) (i : Fin (k + l)) =>
    let x := Law.append E k l (z v.1,r v.2) i
    u x (a ((s v.1,t v.2),i)) / μ.p x
  have e (v : F × G) :
      (∑ i, f v i) = (∑ i : Fin k, f v (finSumFinEquiv (.inl i))) +
        ∑ i : Fin l, f v (finSumFinEquiv (.inr i)) :=
    (Fintype.sum_equiv finSumFinEquiv (f v ∘ finSumFinEquiv) _ (fun _ => rfl)).symm.trans
      (Fintype.sum_sum_type _)
  change (ν.prod ρ).p.expect (fun w => ∑ i, f w i) = _
  simp_rw [e]
  rw [ProbDist.expect_add]
  congr 1
  · simp only [f,Law.append_apply,Sum.elim_inl,ProbDist.expect,Fintype.sum_prod_type,
      prod_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc,mul_left_comm]
  simp only [f,Law.append_apply,Sum.elim_inr,ProbDist.expect,Fintype.sum_prod_type,
    prod_apply,Finset.mul_sum,mul_assoc]

variable [Fintype A] [Nonempty A]

theorem _root_.Rati.Learning.Channel.optimum_attained {Y : Type} [Fintype Y]
    (M : Channel E Y ℝ) (v : E → A → ℝ) :
    ∃ d, M.optimum v = M.payoff v d := by
  classical
  exact finMax_exists _

/-- The public signal and index of the concatenation have exactly
the value of choosing one of the two experiments by length. -/
theorem append_optimum :
    (k + l : ℕ) * ((h.append_words g).withIndex (Prod.map s t)).optimum u =
      k * (h.withIndex s).optimum u + l * (g.withIndex t).optimum u := by
  apply le_antisymm
  · obtain ⟨a,b⟩ := Channel.optimum_attained ((h.append_words g).withIndex (Prod.map s t)) u
    rw [b,h.append_payoff g]
    conv_rhs => lhs; rw [← ρ.p.expect_const ((k:ℝ) * _)]
    conv_rhs => rhs; rw [← ν.p.expect_const ((l:ℝ) * _)]
    exact add_le_add
      (ρ.p.expect_mono fun _ => mul_le_mul_of_nonneg_left
        ((h.withIndex s).payoff_le_optimum u _) (Nat.cast_nonneg k))
      (ν.p.expect_mono fun _ => mul_le_mul_of_nonneg_left
        ((g.withIndex t).payoff_le_optimum u _) (Nat.cast_nonneg l))
  obtain ⟨a,e⟩ := Channel.optimum_attained (h.withIndex s) u
  obtain ⟨b,f⟩ := Channel.optimum_attained (g.withIndex t) u
  let d := fun w : (S × T) × Fin (k + l) =>
    Sum.elim (fun i => a (w.1.1,i)) (fun j => b (w.1.2,j)) (finSumFinEquiv.symm w.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (((h.append_words g).withIndex
    (Prod.map s t)).payoff_le_optimum u d) (Nat.cast_nonneg _))
  rw [h.append_payoff g,e,f]
  simp only [d,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Prod.mk.eta,
    ProbDist.expect_const,le_refl]

end Rati.Condensation.Law.Push
