/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityProtocol
import Rati.Condensation.ParityParallelReduction
import Rati.Condensation.ParityEventLaws

/-!
# Budget comparisons for protocols reducible to two marks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Protocol
open Set Parallel

/-- A two-mark description of the lower boundary. A message can be
replaced by marks of the indicated widths. Realization with fixed
laws requires actual events, which can be more restrictive. -/
structure Marks (P : Protocol) (n : Noise) (price : ℝ → ℝ → ℝ × ℝ × ℝ) : Prop where
  lower : ∀ {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V} {z},
    z ∈ P.available n μ ν →
    ∃ q, Width (Axis.ofMask μ) q ∧ ∃ r, Width (Axis.ofMask ν) r ∧ price q r ≤ z
  realize : ∀ {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V} {q r},
    Weak.HasEvent μ q → Weak.HasEvent ν r → price q r ∈ P.available n μ ν

namespace Marks
variable {P : Protocol} {n : Noise} {price : ℝ → ℝ → ℝ × ℝ × ℝ} (m : Marks P n price)
  {q r : ℝ} {t : ℝ × ℝ × ℝ}
include m

theorem binary (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1) :
    ∃ μ ν : Law Bool, price q r ∈ P.available n μ ν := by
  obtain ⟨μ,u⟩ := Weak.HasEvent.binary a
  obtain ⟨ν,v⟩ := Weak.HasEvent.binary b
  exact ⟨μ,ν,m.realize u v⟩

theorem common (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1) :
    ∃ μ : Law (Option Bool), price q r ∈ P.available n μ μ := by
  obtain ⟨μ,u,v⟩ := Weak.HasEvent.common a b
  exact ⟨μ,m.realize u v⟩

theorem attainable (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1) :
    price q r ∈ P.attainable n := by
  obtain ⟨_,_,h⟩ := m.binary a b
  exact P.of_available h

theorem budget_iff :
    P.feasible n t ↔ ∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, price q r ≤ t := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,h⟩,le⟩
    obtain ⟨q,a,r,b,lo⟩ := m.lower h
    exact ⟨q,a.bounds _,r,b.bounds _,lo.trans le⟩
  rintro ⟨q,hq,r,hr,c⟩
  exact ⟨_,m.attainable hq hr,c⟩

theorem binary_iff :
    P.feasible n t ↔ ∃ (μ ν : Law Bool), ∃ z ∈ P.available n μ ν, z ≤ t := by
  constructor
  · intro h
    obtain ⟨q,hq,r,hr,c⟩ := m.budget_iff.mp h
    obtain ⟨μ,ν,k⟩ := m.binary hq hr
    exact ⟨μ,ν,_,k,c⟩
  rintro ⟨μ,ν,z,h,le⟩
  exact ⟨z,P.of_available h,le⟩

theorem common_iff :
    P.feasible n t ↔ ∃ (μ : Law (Option Bool)), ∃ z ∈ P.available n μ μ, z ≤ t := by
  constructor
  · intro h
    obtain ⟨q,hq,r,hr,c⟩ := m.budget_iff.mp h
    obtain ⟨μ,k⟩ := m.common hq hr
    exact ⟨μ,_,k,c⟩
  rintro ⟨μ,z,h,le⟩
  exact ⟨z,P.of_available h,le⟩

end Marks

end Rati.Condensation.NoisyParity.Masks.Protocol
