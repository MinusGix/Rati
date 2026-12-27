/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorTable
import Rati.Condensation.OptimalSupport

/-!
# Extending strict posterior tests to all near minimizers

One additional column preserves an arbitrary posterior statistic.
Its continuity on a compact set gives a bound uniform over
randomized forecasts of unrestricted finite size.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {u v : F} {t : ℝ}
    {x : Bool → E → X}
open Function

open PosteriorTable

abbrev StatLabels (E : Type) [Fintype E] := Fin (Fintype.card E + 3)

theorem reduce_statistic (x : Bool → E → X) (h : ν.Push μ p) (s : F → S)
    (f : (E → ℝ) → ℝ) :
    ∃ a ∈ allowed μ (StatLabels E), tableRates μ x id a.1 ≤ price x h s ∧
      value f a = ν.p.expect (fun w => f (ν.posterior p s (s w))) := by
  obtain ⟨G,_,ρ,r,b,d,q,u,j,l,k⟩ := reduce_conditionals x id h s
    (L := StatLabels E) (fun (_ : Unit) _ y => f (ν.posterior p s y))
    (by simp [StatLabels,add_assoc])
  let e := fun a => (r a,b a)
  let a := (ρ.mass e,ρ.posterior r b)
  have y : a ∈ allowed μ (StatLabels E) := pad (e := e) q
  refine ⟨a,y,?_,?_⟩
  · have m : tableRates μ x id a.1 = price x q b :=
      table_price x (e := e) q (fun _ => rfl)
    rw [m,price_iff]
    obtain ⟨l₁,l₂,l₃⟩ := (price_iff x h s).mp le_rfl
    change ν.given p s ≤ ρ.given r b at j
    simp only [u]
    exact ⟨by linarith only [l₁,j],by linarith only [l₂,j],by linarith only [l₃,j]⟩
  · refine (average (e := e) (ν := ρ) y (fun _ => rfl) f).trans ?_
    change ρ.p.expect (fun w => f (ρ.posterior r b (b w))) = _
    simp_rw [l]
    exact k ()

theorem stable_statistic (μ : Law E) (x : Bool → E → X) {f : (E → ℝ) → ℝ}
    (c : Continuous f)
    (good : ∀ {F S : Type} [Fintype F] {ν : Law F} {p : F → E}
      (h : ν.Push μ p) (s : F → S), price x h s = singleRate μ x →
      0 < ν.p.expect (fun w => f (ν.posterior p s (s w)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {F S : Type} [Fintype F] {ν : Law F} {p : F → E}
      (h : ν.Push μ p) (s : F → S), price x h s < singleRate μ x + δ →
      δ ≤ ν.p.expect (fun w => f (ν.posterior p s (s w))) := by
  let R := singleRate μ x
  let g := fun a : Table E (StatLabels E) => max (tableRates μ x id a.1 - R) (value f a)
  have k : Continuous g := (((continuous_tableRates μ x id).comp continuous_fst).sub
    continuous_const).max (continuous_value c)
  obtain ⟨b,m,_,_⟩ := reduce_statistic x μ.push_id id f
  obtain ⟨a,y,u⟩ := (compact μ (StatLabels E)).exists_isMinOn ⟨b,m⟩ k.continuousOn
  have high : 0 < g a := by
    obtain ⟨G,_,ρ,e,_,h,j⟩ := Weighted.restrict y.1.1
    unfold g
    rw [table_price x h j,average y j f]
    rcases (price_floor x h (Prod.snd ∘ e)).eq_or_lt with t|t
    · exact lt_max_of_lt_right (good h _ t.symm)
    exact lt_max_of_lt_left (sub_pos.mpr t)
  refine ⟨g a,high,fun {_ _} _ {_ _} h s l => ?_⟩
  obtain ⟨v,d,w,o⟩ := reduce_statistic x h s f
  rw [← o]
  have t : g a ≤ max (tableRates μ x id v.1 - R) (value f v) := u d
  exact (le_max_iff.mp t).resolve_left (not_le.mpr (by unfold R; linarith only [w,l]))

end Rati.Condensation.TwoReader.Experiment
