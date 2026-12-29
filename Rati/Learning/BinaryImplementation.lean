/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryHistory

/-! # A single channel implements a local survey on all populations -/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Real Experiments Panel.RandomReport

variable {Θ : Type*} {U Y : ℕ → Type*} [∀ i, Fintype (U i)] [∀ i, Fintype (Y i)]
    {N : ℕ → ℕ} {p : Sequence Θ U} {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {x y : Θ} {n : ℕ}

/-- Before any local questions are asked. -/
def original (N : ℕ → ℕ) (p : Sequence Θ U) : Sequence Θ (History (Outputs N U)) :=
  accumulated fun i x => (p i x).iid (N i)

private def extendKernel
    (I : History (Outputs N U) n → ProbDist (History (Outputs N Y) n) ℝ)
    (H : History (Outputs N Y) n → Outputs N U n → ProbDist (Outputs N Y n) ℝ)
    (w : History (Outputs N U) (n + 1)) : ProbDist (History (Outputs N Y) (n + 1)) ℝ where
  prob z := I (Fin.init w) (Fin.init z) * H (Fin.init z) (w (Fin.last n)) (z (Fin.last n))
  nonneg z := mul_nonneg ((I _).nonneg _) ((H _ _).nonneg _)
  sum_eq_one := by
    rw [← (Fin.snocEquiv (fun i : Fin (n + 1) => Outputs N Y i.val)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last,
      ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]

private theorem bind_extendKernel
    (I : History (Outputs N U) n → ProbDist (History (Outputs N Y) n) ℝ)
    (H : History (Outputs N Y) n → Outputs N U n → ProbDist (Outputs N Y n) ℝ)
    (p : Sequence Θ U) (x : Θ) (z : History (Outputs N Y) (n + 1)) :
    (original N p (n + 1) x).bind (extendKernel I H) z =
      (original N p n x).bind I (Fin.init z) *
        ((p n x).iid (N n)).bind (H (Fin.init z)) (z (Fin.last n)) := by
  rw [bind_apply, ← (Fin.snocEquiv (fun i : Fin (n + 1) => Outputs N U i.val)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    bind_apply, bind_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [original, accumulated, pi_apply, extendKernel,
    Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact mul_mul_mul_comm _ _ _ _

variable {P : Θ → ProbDist (History (Outputs N Y) n) ℝ}

/-- A survey has one implementation as a channel from the full records.
The very same channel is causal under every other sampling law. -/
theorem Causal.implementation (Θ' : Type*) (h : Causal K p n P) :
    ∃ I : History (Outputs N U) n → ProbDist (History (Outputs N Y) n) ℝ,
      (∀ x, P x = (original N p n x).bind I) ∧
      ∀ q : Sequence Θ' U, Causal K q n (fun y => (original N q n y).bind I) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => ProbDist.dirac default, fun x => ?_, fun _ => trivial⟩
    ext w
    have a := (P x).sum_eq_one
    rw [Fintype.sum_unique] at a
    rw [Subsingleton.elim w default, a, bind_apply]
    simp [original, accumulated]
  | succ n ih =>
    obtain ⟨A, H, ha, hh, e⟩ := h
    obtain ⟨I, hI, hq⟩ := ih ha
    refine ⟨extendKernel I H, fun x => ?_, fun q => ⟨_, H, hq q, hh, bind_extendKernel I H q⟩⟩
    ext z
    rw [e, hI, bind_extendKernel]

end Rati.Learning.BinaryLink
