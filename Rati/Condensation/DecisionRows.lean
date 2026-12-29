/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DecisionCover

/-!
# One deterministic table in place of random decisions

Charge each input the divergence of its lottery from a reference
distribution. The distribution of the inputs can be arbitrary.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning ProbDist

variable {X B J T : Type} [Fintype X] [Fintype B] [Fintype J] [Fintype T]

/-- The loss counts, label alphabet and number of tests pay
separate logarithmic charges. -/
def decisionOverhead (m b j : ℕ) :=
  log (m : ℝ) + Cover.overhead b + log (j + 1 : ℝ)

theorem kl_as_cost (q p : Law B) :
    klDiv q.p p.p = q.p.expect (fun b => log (q.p b) - log (p.p b)) := by
  unfold klDiv expect
  exact Finset.sum_congr rfl fun b _ => by rw [log_div (q.pos b).ne' (p.pos b).ne']

theorem decision_rows_map {D : Type} [Finite D] (μ : Law X) (q : X → Law B) (p : Law B)
    (read : B → D) (z : X → D → T) (d : J → T → ℝ) (best : X → D)
    (h : ∀ i a b, d i (z a (best a)) ≤ d i (z a b)) :
    ∃ f : X → D,
      μ.H f ≤ μ.p.expect (fun a => klDiv (q a).p p.p) +
        decisionOverhead (Fintype.card T) (Fintype.card B) (Fintype.card J) ∧
      ∀ i, μ.p.expect (fun a => d i (z a (f a))) ≤
        μ.p.expect (fun a => (q a).p.expect (fun b => d i (z a (read b)))) := by
  let ν := μ.compound (A:=fun _ => B) q
  let s : (Σ _ : X, B) → B := Sigma.snd
  obtain ⟨f,cost,loss⟩ := (μ.compound_fst (A:=fun _ => B) q).decision_cover_map s read z d best h
  refine ⟨f,cost.trans ?_,fun i => (loss i).trans_eq
    (μ.compound_expect (A:=fun _ => B) q (fun u => d i (z u.1 (read u.2))))⟩
  have ref := (ν.reference_entropy s p.p p.p.nonneg (fun _ => p.pos _) p.p.sum_eq_one.le).1
  have price : ν.p.expect (fun w => -log (p.p (s w))) - ν.given s Sigma.fst =
      μ.p.expect (fun a => klDiv (q a).p p.p) := by
    rw [compound_expect,compound_given,← expect_sub]
    apply expect_congr
    intro a
    change (q a).p.expect (fun b => -log (p.p b)) - (q a).H id = _
    have eq : (q a).H id = (q a).p.expect (fun b => -log ((q a).p b)) := by
      rw [H,ProbDist.expect]
      exact Finset.sum_congr rfl fun b _ => by rw [id_eq,(q a).push_id b]
    rw [eq,← expect_sub,kl_as_cost]
    apply expect_congr
    intro b
    ring
  rw [← price,decisionOverhead]
  simp only [← add_assoc]
  gcongr

theorem decision_rows (μ : Law X) (q : X → Law B) (p : Law B)
    (z : X → B → T) (d : J → T → ℝ) (best : X → B)
    (h : ∀ i a b, d i (z a (best a)) ≤ d i (z a b)) :
    ∃ f : X → B,
      μ.H f ≤ μ.p.expect (fun a => klDiv (q a).p p.p) +
        decisionOverhead (Fintype.card T) (Fintype.card B) (Fintype.card J) ∧
      ∀ i, μ.p.expect (fun a => d i (z a (f a))) ≤
        μ.p.expect (fun a => (q a).p.expect (fun b => d i (z a b))) :=
  μ.decision_rows_map q p id z d best h

end Rati.Condensation.Law
