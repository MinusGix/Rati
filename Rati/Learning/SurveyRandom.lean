/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SurveyUniform
import Rati.Learning.RandomReport

/-!
# Predetermined questions with independent private coins

The same question may be repeated across many people. Its answer
law then matters through one probability vector, regardless of
how many times it is used.
-/

noncomputable section
namespace Rati.Learning.Panel.Survey
open Filter Set Classification
open scoped Topology

open RandomReport

variable {Y A : Type*} [Fintype Y] [Fintype A]

theorem agree_except (a : A) (p q : ProbDist A ℝ) (h : ∀ b, b ≠ a → p b = q b) :
    p = q := by
  classical
  ext b
  by_cases e : b = a
  · subst b
    have hs := p.sum_eq_one.trans q.sum_eq_one.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ q.prob (Finset.mem_univ a)] at hs
    have he : ∑ b ∈ Finset.univ.erase a, p b = ∑ b ∈ Finset.univ.erase a, q b :=
      Finset.sum_congr rfl (fun b hb => h b (Finset.mem_erase.mp hb).1)
    rw [he] at hs
    exact add_right_cancel hs
  exact h b e

theorem bind_question [DecidableEq A] (p : ProbDist Y ℝ) (f : Y → A) :
    p.bind (Channel.ofDet f).kernel = p.map f := by
  ext a
  simp [ProbDist.bind_apply, ProbDist.map_apply, eq_comm]

section
variable {Θ D : Type*} {E : ℕ → Type*} [∀ k, Fintype (E k)] [∀ k, DecidableEq (E k)]
    {Q T : ℕ → Type*} [∀ i, Fintype (T i)]
    {P : Design Θ E} {F : Θ → D} {n N : ℕ → ℕ} [MetricSpace D]

def Mixed (P : Design Θ E) (F : Θ → D) (n N : ℕ → ℕ) (Q T : ℕ → Type*)
    [∀ i, Fintype (T i)] : Prop :=
  ∃ (G : ∀ i, Q i → Channel (E (n i)) (T i) ℝ) (q : ∀ i, Fin (N i) → Q i)
    (d : ∀ i, (Fin (N i) → T i) → D),
    Experiments.Consistent (fun i x => independent (P.law (n i) x) (G i ∘ q i)) F d

theorem mixed (h : Possible P F n N Q T) : Mixed P F n N Q T := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i q => Channel.ofDet ((s i).ask q), fun i => (s i).assign, fun i => (s i).decode,
    fun x ε hε => (hs x ε hε).congr fun i => ?_⟩
  simp only [Experiments.error, Function.comp_apply, independent, bind_question]
  rw [← answers_law, ProbDist.chance, ProbDist.expect_map]
  rfl

theorem raw (h : Mixed P F n N Q T) :
    ∃ R : Estimator E D n N, Consistent P F R := by
  obtain ⟨G, q, d, hd⟩ := h
  exact read_panel (P := P) (n := n) (m := N) (fun i => G i ∘ q i) hd

end

theorem continuous_independent {Θ : Type*} [TopologicalSpace Θ]
    {p : Θ → ProbDist Y ℝ} (h : Continuous fun x => (p x).prob)
    {N : ℕ} (G : Fin N → Channel Y A ℝ) (a : Fin N → A) :
    Continuous fun x => independent (p x) G a := by
  simp only [independent, ProbDist.pi_apply, ProbDist.bind_apply]
  exact continuous_finsetProd _ fun _ _ => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp h).mul continuous_const

end Rati.Learning.Panel.Survey
