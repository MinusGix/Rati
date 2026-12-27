/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.JointSubword
import Rati.Condensation.SignalCharge
import Rati.Condensation.TaggedSignals

/-!
# Entropy charges from exact one-position laws
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {d : Draw (RowData F E n)}

open Record

theorem Mixture.information (a : Mixture w P μ) :
    μ.H id - (w.compound P).given Sigma.snd Sigma.fst =
      w.p.expect (fun i => klDiv (P i).p μ.p) := by
  have c : μ.H id = (w.compound P).p.expect (fun z => -log (μ.p z.2)) := by
    refine Eq.trans ?_ (a.push.expect (fun x => -log (μ.p x))).symm
    exact μ.p.expect_congr fun x => congrArg (fun y => -log y) (μ.push_id x)
  rw [c,compound_expect,compound_given,← ProbDist.expect_sub]
  apply w.p.expect_congr
  intro i
  rw [ProbDist.expect,H,← Finset.sum_sub_distrib,klDiv]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (P i).mass (fun b => (⟨i,b⟩ : Σ _ : F,E).2) x = (P i).p x from (P i).push_id x,
    log_div ((P i).pos _).ne' (μ.pos _).ne']
  ring

theorem Mixture.constant_information (a : Mixture w P μ) {I : ℝ}
    (c : ∀ v, klDiv (P v).p μ.p = I) :
    μ.H id - (w.compound P).given Sigma.snd Sigma.fst = I := by
  rw [a.information,show (fun i => klDiv (P i).p μ.p) = fun _ => I from funext c,
    ProbDist.expect_const]

theorem PublishedRows.private_word {X : Type} (h : PublishedRows w P μ t r d)
    (b : 1 ≤ r) (x : E → X) :
    (law d).given (word n x ∘ state d) Sigma.fst ≤
      n * (w.compound P).given (x ∘ Sigma.snd) Sigma.fst + listCost (Fintype.card F) n r := by
  refine ((law d).given_via_pair _ (hidden d) _).trans (add_le_add ?_ h.hidden_cost)
  let z : Worlds d → Fin n → Σ _ : F,E := fun v i => ⟨hidden d v i,state d v i⟩
  let f := (w.compound P).charge (x ∘ Sigma.snd) Sigma.fst
  have q := ((w.compound P).iid n).given_le_charge (law d) z
    (word n (x ∘ Sigma.snd)) (word n Sigma.fst)
  refine q.trans_eq ?_
  have m (i : Fin n) : (law d).p.expect (fun v => f (z v i)) =
      (w.compound P).given (x ∘ Sigma.snd) Sigma.fst :=
    ((h.single b i).expect f).trans ((w.compound P).expect_charge _ _)
  change (law d).p.expect (fun v => ((w.compound P).iid n).charge _ _ (z v)) = _
  simp_rw [iid_charge]
  rw [← (law d).sum_expect (fun i v => f (z v i))]
  simp [m]

end Rati.Condensation.Law.Marginal
