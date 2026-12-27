/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactRegion
import Rati.Condensation.ExactFull
import Rati.Condensation.FractionPrice

/-!
# Using the requested observation itself as forecast

Compute the price of a given observation directly from its table.
It depends only on the decision set. A more informative forecast
may attain a lower price for the same request.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

/-- Price before optimizing over more informative forecasts. -/
def directPrice (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :=
  tableRates μ x id (fun t : E × D => μ.p t.1 * K t.1 t.2)

theorem direct_observe (x : Bool → E → X) {p : F → E} (h : ν.Push μ p) (d : F → D) :
    directPrice μ x (h.observe d) = price x h d :=
  table_price x (e := fun a => (p a,d a)) h (fun i => (h.observe_mass d i.1 i.2).symm)

theorem direct_floor (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    singleRate μ x ≤ directPrice μ x K := by
  obtain ⟨F,_,ν,p,d,h,rfl⟩ := μ.realize_channel K
  rw [direct_observe]
  exact price_floor x h d

theorem direct_exact (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    ExactAt μ x K (directPrice μ x K) := by
  obtain ⟨F,_,ν,p,d,h,rfl⟩ := μ.realize_channel K
  rw [direct_observe]
  exact exact_of_read x h d (fun _ _ e => e)

theorem direct_congr [Fintype S] (μ : Law E) (x : Bool → E → X)
    {L : Channel E S ℝ} (a : K.decisions = L.decisions) :
    directPrice μ x K = directPrice μ x L := by
  obtain ⟨F,_,ν,p,d,h,rfl⟩ := μ.realize_channel K
  obtain ⟨G,_,ρ,u,t,g,rfl⟩ := μ.realize_channel L
  rw [direct_observe,direct_observe,price_rates,price_rates]
  simp only [Push.state_entropy_eq a,Push.entropy_eq a]

theorem direct_dependence [Fintype S] [NeZero n] {h : ν.Push (μ.iid n) z}
    {d : F → Fin n → D} (a : h.ExactViews s d K r) (l : 1 ≤ r) (x : Bool → E → X) :
    n * directPrice μ x K ≤ price (words n x) h s + dependence ν z s := by
  rw [← direct_congr μ x (Channel.decisions_eq.mpr (a.sampled l)),Push.withIndex,direct_observe]
  exact dependence_price x h s

end Rati.Condensation.TwoReader.Experiment
