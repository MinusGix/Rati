/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.StreamRecovery

/-!
# A single predictor with almost-sure stabilization and optimal rate classes

At each population the set of erroneous times is almost surely finite.
The same predictor has summable weighted errors and exponential accuracy
wherever any consistent procedure can have it.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

open ProbDist

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A} {N : ℕ}
  {g : ℕ → ℝ}

/-- Make a deterministic sequence into a sequence of probability rules. -/
def Reports.procedure (D : Reports E A) : Procedure E A := fun n => Rule.pure (D n)

theorem Rule.pure_chance (D : (Fin N → E) → A) (p : ProbDist E ℝ) (a : A) :
    (Rule.pure D).response p.prob a = (p.iid N).chance (fun w => D w = a) := by
  classical
  rw [Rule.response_eq, chance]
  exact congrArg (p.iid N).expect (funext fun w => by
    by_cases h : D w = a <;> simp [Rule.pure,h,Ne.symm])

theorem Rule.pure_error (D : (Fin N → E) → A) (p : ProbDist E ℝ) (a : A) :
    (p.iid N).chance (fun w => D w ≠ a) = 1 - (Rule.pure D).response p.prob a := by
  classical
  rw [Rule.pure_chance, chance, chance, ← (p.iid N).expect_const (1 : ℝ),
    ← ProbDist.expect_sub]
  exact congrArg (p.iid N).expect (funext fun w => by by_cases h : D w = a <;> simp [h])

/-- The sequence stabilizes to the correct answer on almost every stream. -/
def Stabilizes [MeasurableSpace E] (K : Channel Θ E ℝ) (f : Θ → A)
    (D : Reports E A) : Prop :=
  ∀ θ, ∀ᵐ x ∂(K θ).stream, ∀ᶠ n in atTop, D n (samplePrefix n x) = f θ

variable [MeasurableSpace E] [MeasurableSingletonClass E] {D : Reports E A}

theorem Stabilizes.consistent (h : Stabilizes K f D) : Consistent K f D.procedure := by
  intro θ
  simp only [Reports.procedure,Rule.pure_chance]
  exact (K θ).tendsto_chance (h θ)

theorem stabilizes_of_summable
    (h : ∀ θ, Summable fun n => ((K θ).iid n).chance (fun w => D n w ≠ f θ)) :
    Stabilizes K f D := by
  intro θ
  simpa using (K θ).ae_prefix (P := fun n w => D n w ≠ f θ) (h θ)

variable [Nonempty A]

/-- All three guarantees hold for the same predictor. -/
theorem Learnable.stabilizes (h : Learnable K f) (hinf : Tendsto g atTop atTop)
    (hsub : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ D : Reports E A, Stabilizes K f D ∧
      (∀ θ, WeightedErrors g fun n => ((K θ).iid n).chance (fun w => D n w ≠ f θ)) ∧
      ∀ θ, ExponentialAt K f D.procedure θ ↔ SeparatedAt K f θ := by
  obtain ⟨u,hu,hs,hw⟩ := summable_exponent E hinf hsub
  obtain ⟨F,_,hb,he⟩ := h.deterministic hu hs
  let D : Reports E A := fun n w =>
    if hn : n = 0 then Classical.arbitrary A else
      let : NeZero n := ⟨hn⟩
      F n (empirical w)
  have hD : D.procedure = decideFrequencies F := by
    funext n
    by_cases hn : n = 0 <;> simp [Reports.procedure,D,decideFrequencies,hn]
  have hs' (θ : Θ) : WeightedErrors g fun n =>
      ((K θ).iid n).chance (fun w => D n w ≠ f θ) := by
    apply WeightedErrors.mono (ε := rate E u) hw (fun _ => chance_nonneg _ _)
    filter_upwards [hb θ] with n hn
    rw [Rule.pure_error]
    rw [← hD] at hn
    exact sub_le_comm.mp hn
  exact ⟨D,stabilizes_of_summable
    (fun θ => (hs' θ).summable (fun _ => chance_nonneg _ _) hinf),hs',hD.symm ▸ he⟩

theorem learnable_iff_stabilizes (K : Channel Θ E ℝ) (f : Θ → A) :
    Learnable K f ↔ ∃ D : Reports E A, Stabilizes K f D := by
  refine ⟨fun h => ?_,fun ⟨_,hs⟩ => ⟨_,hs.consistent⟩⟩
  obtain ⟨D,hD,_⟩ := h.stabilizes
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) sqrt_sublinear
  exact ⟨D,hD⟩

end Rati.Learning.Classification
