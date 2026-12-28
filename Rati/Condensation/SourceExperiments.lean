/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedScores
import Rati.Condensation.SpectrumSignal
import Rati.Condensation.ProfileGrid

/-!
# Lifting label tests to a common source block

Read the profile signal through a deterministic label experiment.
The integer scores use the same block. No independence between
these statistics is required.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Filter Consensus
variable {E D K J : Type} [Fintype E] [Fintype D] {σ : Law E} {κ : Law D} {b : J → ℝ}

def Draws (σ : Law E) (κ : Law D) :=
  ∃ (n : ℕ) (f : (Fin n → E) → D), (σ.iid n).Push κ f

theorem Draws.mem (a : Draws σ κ) (d : D) : κ.p d ∈ sourceRing σ := by
  obtain ⟨n,f,t⟩ := a
  rw [← t d]
  exact mass_mem _ _ _

theorem Draws.word (a : Draws σ κ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → E) → Fin k → D, (σ.iid n).Push (κ.iid k) f := by
  obtain ⟨m,f,y⟩ := a
  have z : (σ.iid (k*m)).Push ((σ.iid m).iid k) (Law.flatten E k m).symm := by
    intro w
    rw [← (σ.iid_groups k m).mass,Equiv.symm_comp_self]
    exact push_id _ _
  filter_upwards [eventually_ge_atTop (k*m)] with n h
  have t : (σ.iid n).Push (σ.iid (k*m)) (view (Fin.castLE h)) :=
    tensor_view (fun _ => σ) (Fin.castLE_injective h)
  exact ⟨_,(t.comp z).comp (y.iid k)⟩

theorem scores [Finite J] (u : ∀ j, b j ∈ sourceRing σ) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → E) → J → ℤ,
      Calibrated (σ.iid n) b (fun x j => f x j) := by
  have w : ∀ᶠ n : ℕ in atTop, ∀ j, ∃ f : (Fin n → E) → ℤ,
      (σ.iid n).p.expect (fun x => f x) = b j :=
    eventually_all.mpr fun j => ((score (u j)).pad.mono fun n h => by
      obtain ⟨f,t,_⟩ := h
      exact ⟨f,t⟩)
  filter_upwards [w] with n h
  choose f t using h
  exact ⟨fun x j => f j x,fun j i => by rw [av_integer,t]⟩

variable [Fintype K] [DecidableEq K] {ε : ℝ}

theorem Draws.signal (a : Draws σ κ) (P : Spectrum κ K) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ s : (Fin n → E) → K → ℂ,
      (∀ i k, av (σ.iid n) i (fun x => s x k) = hit (P.node i) k) ∧
      (∀ x, ∑ k, s x k = 1) ∧ ∀ x, CloseTo P ε (s x) := by
  obtain ⟨m,v,t,w,r⟩ := P.signal p
  filter_upwards [a.word m] with n h
  obtain ⟨f,e⟩ := h
  refine ⟨v ∘ f,fun i k => ?_,fun x => w _,fun x => r _⟩
  exact (av_push e i (fun x => v x k)).trans ((P.avg_eq i _).symm.trans (t _ _))

omit [Fintype K] in
theorem Spectrum.indicators [Finite K] (P : Spectrum κ K) :
    ∃ (n : ℕ) (f : (Fin n → D) → K → ℂ), ∀ i k,
      ∑ a, act i ((κ.iid n).p a) * f a k = hit (P.node i) k := by
  obtain ⟨n,f,t⟩ := P.tests
  exact ⟨n,f,fun i k => (P.avg_eq i _).symm.trans (t _ _)⟩

end Rati.Condensation.Law.Marginal.Arithmetic
