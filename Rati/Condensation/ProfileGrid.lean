/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProfileReplacement

/-!
# Repair and normalization preserve arbitrarily accurate profile estimates
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus Topology Filter
variable {D K J X : Type} [Fintype D] {κ : Law D} {P : Spectrum κ K} [Fintype J]
    [Fintype X] [Fintype K] [DecidableEq K] {μ : Law X} {b : J → ℝ} {β : K → J → ℂ}
    {c : J → ℤ} {a : J → ℂ} {g N : ℕ} {ε : ℝ}

def CloseTo (P : Spectrum κ K) (ε : ℝ) (s : K → ℂ) :=
  ∃ i : P.Physical, ∀ k, ‖s k - hit i.val k‖ ≤ ε

theorem Decodes.grid (l : Decodes P b β) (h : LinearIndependent ℤ b)
    (n : 1 < N) (d : g ∣ N) (p : 0 < ε)
    (u : ∑ j, (c j : ℝ) * b j = 1) (q : ∀ j, Mesh g (a j)) (z : normed c a = 1)
    (f : X → J → ℤ) (e : Calibrated μ b (fun x j => f x j))
    (s : X → K → ℂ) (m : ∀ i k, av μ i (fun x => s x k) = hit (P.node i) k)
    (t : ∀ x, ∑ k, s x k = 1) (r : ∀ x, CloseTo P (ε / 2) (s x)) :
    ∃ (L : ℕ) (M : X → J → ℂ), Calibrated μ b M ∧
      (∀ x, normed c (M x) = 1) ∧ (∀ x j, Mesh (N^L) (M x j)) ∧
      ∀ x, CloseTo P ε (decode β (M x)) := by
  let T (x : X) (j : J) : ℂ := (replaceProfile P b β (fun k => f x k) (s x) j).re
  have y : Calibrated μ b T := fun j => av_real (l.replace_mean e m j)
  obtain ⟨M,w,v⟩ := calibrated_grid n d u q z f e T y (fun _ _ => by simp [T])
    (fun x => l.replace_normed h u _ (t x))
  have b' : ∀ᶠ L : ℕ in atTop, ∀ x k,
      ‖decode β (M L x) k - decode β (T x) k‖ < ε/2 := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun k => ?_
    have a' : Continuous (fun V : X → J → ℂ => decode β (V x) k) := by unfold decode; fun_prop
    simp only [← dist_eq_norm]
    exact Metric.tendsto_nhds.mp ((a'.tendsto _).comp w) _ (half_pos p)
  obtain ⟨L,o⟩ := b'.exists
  refine ⟨L+1,M L,(v L).1,(v L).2.1,(v L).2.2,fun x => ?_⟩
  obtain ⟨i,d'⟩ := r x
  refine ⟨i,fun k => (norm_sub_le_norm_sub_add_norm_sub _ (decode β (T x) k) _).trans ?_⟩
  exact (add_le_add (o x k).le (l.replace_near h (fun j => f x j) d' k)).trans (add_halves _).le

end Rati.Condensation.Law.Marginal.Arithmetic
