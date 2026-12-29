/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramEntropy
import Rati.Condensation.TwoReaderExtra
import Rati.Condensation.ShuffleTests

/-!
# The price of adding exact statistical reuse to an existing file

The least possible increase in public entropy is the entropy of
the counts conditional on the existing file. This also bounds the
increase in the two-reader objective. One count is redundant.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E S X : Type} [Fintype E] {n : ℕ} (μ : Law E)

private theorem partial_bound (n : ℕ) (A : Finset E) :
    (μ.iid n).H (fun w (e : A) => counts n w e.val) ≤
    A.card * (log (n+1:ℝ) / 2 + (1 + log 4)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have e := (μ.iid n).H_congr (f := fun w (a : (∅ : Finset E)) => counts n w a.val)
      (g := fun _ => ()) (fun _ _ => by simp [funext_iff])
    rw [e,H_const]
    simp
  | @insert a A ha ih =>
    have h : Function.FactorsThrough (fun w (e : (insert a A : Finset E)) => counts n w e.val)
        (fun w => (counts n w a,fun e : A => counts n w e.val)) := by
      intro w v e
      funext ⟨i,hi⟩
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact (Prod.mk.inj e).1
      exact congrFun (Prod.mk.inj e).2 ⟨i,h⟩
    refine ((μ.iid n).H_mono h).trans (((μ.iid n).H_pair_le _ _).trans
      ((add_le_add (one_count μ a n) ih).trans_eq ?_))
    rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    ring

omit [Fintype E] in
theorem equal_except [Finite E] (a : E) {v w : Sample E n}
    (h : ∀ e, e ≠ a → counts n v e = counts n w e) :
    counts n v = counts n w := by
  classical
  let := Fintype.ofFinite E
  have k := counts_sum n v (fun _ => 1)
  have l := counts_sum n w (fun _ => 1)
  simp only [mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at k l
  have t : (∑ i ∈ Finset.univ.erase a, ((counts n v i).val : ℝ)) =
      ∑ i ∈ Finset.univ.erase a, ((counts n w i).val : ℝ) :=
    Finset.sum_congr rfl fun i hi => by rw [h _ (Finset.mem_erase.mp hi).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),t] at k
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at l
  funext i
  by_cases e : i = a
  · subst i
    apply Fin.ext
    exact_mod_cast add_left_cancel (k.trans l.symm)
  exact h i e

theorem entropy_bound (n : ℕ) : (μ.iid n).H (counts n) ≤
    (Fintype.card E - 1 : ℝ) * (log (n+1:ℝ) / 2 + (1 + log 4)) := by
  classical
  obtain ⟨a⟩ := μ.nonempty
  have b := partial_bound μ n (Finset.univ.erase a)
  rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨a⟩),Nat.cast_one] at b
  refine le_trans ((μ.iid n).H_mono ?_) b
  exact fun _ _ e => equal_except a (fun j h => congrFun e ⟨j,by simp [h]⟩)

theorem alphabet_bound (n : ℕ) : (μ.iid n).H (counts n) ≤
    log (Nat.choose (Fintype.card E + n - 1) n) := by
  classical
  rw [(μ.iid n).H_congr (g := bag) (fun v w => (bag_eq v w).symm),
    ← Sym.card_sym_eq_choose (α := E)]
  exact Law.H_card _ _

/-- Appending the counts minimizes the entropy increment among exact
refinements. They need not minimize the full two-reader objective. -/
theorem upgrade (x : Bool → E → X) (s : Sample E n → S) :
    let ρ := μ.iid n
    let u := fun w => (counts n w,s w)
    Function.FactorsThrough (counts n) u ∧
    ρ.H u - ρ.H s = ρ.given (counts n) s ∧
    (∀ {T : Type} (t : Sample E n → T), Function.FactorsThrough s t →
      Function.FactorsThrough (counts n) t → ρ.given (counts n) s ≤ ρ.H t - ρ.H s) ∧
    objective ρ (words n x) u ≤ objective ρ (words n x) s + ρ.given (counts n) s ∧
    ρ.given (counts n) s ≤ min (log (Nat.choose (Fintype.card E + n - 1) n))
      ((Fintype.card E - 1 : ℝ) * (log (n+1:ℝ) / 2 + (1 + log 4))) := by
  intro ρ u
  refine ⟨fun _ _ e => congrArg Prod.fst e,rfl,fun _ h k =>
    sub_le_sub (ρ.H_mono (fun _ _ e => Prod.ext (k e) (h e))) le_rfl,
    refinement_cost ρ _ (s := s) (t := u) (fun _ _ e => congrArg Prod.snd e),?_⟩
  exact (ρ.given_le_H _ _).trans (le_min (alphabet_bound μ n) (entropy_bound μ n))

end Rati.Condensation.TwoReader.Histogram
