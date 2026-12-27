/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalSignal
import Rati.Condensation.AgreementEntropy

/-!
# How much does the list reveal about a secretly selected entry?
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F E B : Type} [Fintype F] (ν : Law F) {m : ℕ} [NeZero m]
  (y : F → Fin m → E) (t : F → B)

/-- The index is hidden, so the posterior depends only on the counts. -/
theorem hidden_posterior (a : F) (b : E) :
    (ν.prod (position m)).posterior (fun w => y w.1 w.2) Prod.fst a b =
      (counts m (y a) b).val * (m:ℝ)⁻¹ := by
  classical
  rw [posterior,ν.prod_fst,Law.mass,Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp only [Prod.mk.injEq,and_true,prod_apply]
    have r (i : Fin m) : (position m).p i = (m:ℝ)⁻¹ := by simp [position]
    simp_rw [r]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,counts]
    rw [div_eq_iff (ν.pos a).ne']
    ring
  · intro i _ g
    simp [g]
  simp

theorem hidden_given :
    (ν.prod (position m)).given (fun w => y w.1 w.2) Prod.fst =
      (ν.prod (position m)).given (fun w => y w.1 w.2)
        (fun w => (counts m (y w.1),t w.1)) := by
  apply given_eq_of_read _ _ (fun _ _ e => congrArg (fun a => (counts m (y a),t a)) e)
  intro b u v e
  dsimp only
  rw [hidden_posterior,hidden_posterior,show counts m (y u.1) = counts m (y v.1)
    from congrArg Prod.fst e]

variable [Fintype E]

/-- No independence or symmetry of the entries is required. -/
theorem hidden_lower :
    ν.given y t ≤ m * (ν.prod (position m)).given (fun w => y w.1 w.2) Prod.fst +
      Fintype.card E * log (m + 1 : ℝ) := by
  classical
  let q := fun a => counts m (y a)
  let r := fun a => (q a,t a)
  have c : ν.H q ≤ Fintype.card E * log (m + 1 : ℝ) := by
    rw [← entropy_map]
    exact (entropy_le_log_card _).trans_eq (by simp [log_pow])
  have e : ν.given y t ≤ ν.given y r + ν.H q := by
    have a : ν.H (fun w => (y w,t w)) ≤ ν.H (fun w => (y w,r w)) :=
      ν.H_mono fun _ _ h => congrArg (fun v => (v.1,v.2.2)) h
    have d : ν.H r ≤ ν.H q + ν.H t := ν.H_pair_le _ _
    unfold given
    linarith only [a,d]
  refine e.trans (add_le_add ?_ c)
  rw [ν.hidden_given y t]
  let P := ν.prod (position m)
  have a : P.given (fun w => y w.1 w.2) (fun w => (r w.1,w.2)) ≤
      P.given (fun w => y w.1 w.2) (r ∘ Prod.fst) :=
    P.given_le _ (fun _ _ h => congrArg Prod.fst h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg m))
  rw [sampled_given]
  exact ν.given_word_le r y

end Rati.Condensation.Law
