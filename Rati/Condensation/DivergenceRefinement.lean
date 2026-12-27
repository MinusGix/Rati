/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DivergenceMessage
import Rati.Learning.Minimax

/-!
# Posterior change under a refinement

Measure entropy reduction by relative entropy, allowing zeros.
The change of any event probability has a squared bound.
-/

noncomputable section
namespace Rati.Condensation.Law.Relative
open Real Set Rati.Learning

open Local

variable {E F S T : Type} [Fintype E] [Fintype F] {ν : Law F} {z : F → E}
    {s : F → S} {t : F → T}

theorem equal_kl {q p : ProbDist E ℝ} (a : AbsCont q p) :
    divergence q.prob p.prob = klDiv q p := by
  have k (x : E) : q x * (log (q x) - log (p x)) = q x * log (q x / p x) := by
    by_cases e : q x = 0
    · simp [e]
    rw [log_div e (a x e)]
  simp only [divergence,remainder,k,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    q.sum_eq_one,p.sum_eq_one,sub_add_cancel,klDiv]

theorem event_sq {q p : ProbDist E ℝ} (a : AbsCont q p) (A : Finset E) :
    2 * ((∑ x ∈ A, q x) - ∑ x ∈ A, p x)^2 ≤ divergence q.prob p.prob := by
  rw [equal_kl a]
  exact le_trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr
    ((abs_event_sub_le_tvDist q p A).trans (le_abs_self _))) (by norm_num))
    (pinsker_ineq _ _ a)

theorem posterior_ac (h : Function.FactorsThrough s t) (ν : Law F) (z : F → E) (v : F) :
    AbsCont (atMessage ν z t v) (atMessage ν z s v) := by
  intro x e
  obtain ⟨w,r,j⟩ := ν.posterior_hit z t v x
    ((ν.posterior_nonneg z x t (t v)).lt_of_ne (Ne.symm e))
  change ν.posterior z s (s v) x ≠ 0
  rw [← h r,← j]
  exact (ν.posterior_pos _ _ _).ne'

theorem refinement (h : Function.FactorsThrough s t) (ν : Law F) (z : F → E) :
    ν.p.expect (fun v => divergence (ν.posterior z t (t v)) (ν.posterior z s (s v))) =
      ν.given z s - ν.given z t := by
  have g : ∀ v, ∑ x, ν.posterior z s (s v) x = 1 :=
    fun v => (atMessage ν z s v).sum_eq_one
  let f := Function.extend t s (fun _ => s (Classical.choice ν.nonempty))
  have e (v) : f (t v) = s v := h.extend_apply _ _
  have d := expected_on ν z t (fun b => ν.posterior z s (f b)) (fun v => by rw [e]; exact g v)
  simp only [e,← ν.given_log] at d
  exact d

theorem tv_change (h : Function.FactorsThrough s t) (ν : Law F) (z : F → E) :
    ν.p.expect (fun v => 2 * (tvDist (atMessage ν z s v) (atMessage ν z t v))^2) ≤
      ν.given z s - ν.given z t := by
  refine le_trans ?_ (refinement h ν z).le
  apply ν.p.expect_mono
  intro v
  rw [tvDist_symm]
  have a := posterior_ac h ν z v
  exact (pinsker_ineq _ _ a).trans_eq (equal_kl a).symm

omit [Fintype E] in
theorem change_sq [Finite E] (h : Function.FactorsThrough s t) (ν : Law F) (z : F → E) (x : E) :
    ν.p.expect (fun v => 2 * (ν.posterior z t (t v) x - ν.posterior z s (s v) x)^2) ≤
      ν.given z s - ν.given z t := by
  classical
  let _ := Fintype.ofFinite E
  have a := ν.p.expect_mono fun v => event_sq (posterior_ac h ν z v) {x}
  simp only [Finset.sum_singleton,atMessage] at a
  refine a.trans_eq ?_
  exact refinement h ν z

end Rati.Condensation.Law.Relative
