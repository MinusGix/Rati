/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DisclosureRegion
import Rati.Condensation.PosteriorMean

/-!
# An experiment is a translation of ordinary condensation

This is independent of the choice of finite probability space
realizing the channel. At positive tolerance take the union of
the translated regions over nearby channels.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E G F X Y D B : Type} [Fintype E] [Fintype G] [Fintype F]
    {μ : Law E} {ρ : Law G} {ν : Law F} {p : G → E} {u : F → G}
    {q : F → B} {d : G → D} {x : Bool → E → X} {r : Option Bool → ℝ}

variable [Fintype D] {K : Channel E D ℝ} {t : ℝ}

theorem disclosure_iff (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :
    Allocated μ x (h.observe d) r ↔
      r - disclosure x h d ∈ unconstrained ρ (augmented x p d) := by
  classical
  let z := fun w => (p w,d w)
  let a : range z → E := fun w => w.val.1
  let b : range z → D := fun w => w.val.2
  obtain ⟨τ,k⟩ := ρ.to_range z
  have j : τ.Push μ a := fun e => (k.mass a e).symm.trans (h e)
  have l : Injective (fun w => (a w,b w)) := fun _ _ e => Subtype.ext e
  have e : h.observe d = j.observe b := SameLaw.observe (fun m => k.mass (fun w => (a w,b w)) m) _ _
  rw [e,disclosure_support x j l,← disclosure_pull x j b k,
    ← unconstrained_pull (augmented x a b) k]
  rfl

theorem disclosure_budgets (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :
    Budgets μ x (h.observe d) 0 =
      (disclosure x h d + ·) '' unconstrained ρ (augmented x p d) := by
  ext r
  rw [budgets_zero,disclosure_iff]
  constructor
  · exact fun a => ⟨_,a,add_sub_cancel _ _⟩
  rintro ⟨s,b,rfl⟩
  rwa [add_sub_cancel_left]

/-- Exact reduction for the entire region, with one choice of output
law common to all three coordinates. -/
theorem disclosure_region :
    r ∈ Budgets μ x K t ↔
      ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (p : G → E) (d : G → D)
        (h : ρ.Push μ p), (∀ e, tvDist (K e) (h.observe d e) ≤ t) ∧
          r - disclosure x h d ∈ unconstrained ρ (augmented x p d) := by
  constructor
  · rintro ⟨L,u,k⟩
    obtain ⟨G,i,ρ,p,d,h,rfl⟩ := μ.realize_channel L
    exact ⟨G,i,ρ,p,d,h,k,(disclosure_iff x h d).mp u⟩
  rintro ⟨G,i,ρ,p,d,h,k,b⟩
  exact ⟨_,(disclosure_iff x h d).mpr b,k⟩

theorem disclosure_center (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D)
    {v : ℝ} :
    disclosure x h d + (fun _ => v) ∈ Budgets μ x (h.observe d) 0 ↔
      singleRate ρ (augmented x p d) ≤ v := by
  rw [budgets_zero,disclosure_iff,add_sub_cancel_left,unconstrained_uniform]

theorem disclosure_attained (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :
    disclosure x h d ∈ Budgets μ x (h.observe d) 0 ↔ HasPerfect (augmented x p d) ρ := by
  rw [budgets_zero,disclosure_iff,sub_self]
  change (fun _ => (0 : ℝ)) ∈ _ ↔ _
  rw [unconstrained_uniform,← singleRate_zero_iff]
  exact ⟨fun l => l.antisymm (singleRate_nonneg _ _),fun e => e.le⟩

end Rati.Condensation.TwoReader.Experiment
