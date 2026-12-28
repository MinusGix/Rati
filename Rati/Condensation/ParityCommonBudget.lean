/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWindowLimit

/-!
# The exact entropy budget for one common law at every noise

Choose a finite law before learning the noise. Draw independent
copies for the readers. The records may still depend on the noise.
The smallest budget allowing arbitrarily small uniform cost error is
the entropy of one idle outcome followed by a geometric tail.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open Priority Search EventGrid Filter Topology

variable {b ε : ℝ}

theorem peak_mem : star.r ∈ Ioc (0 : ℝ) (1 / 2) :=
  ⟨by linarith only [star.hr.1],by linarith only [star.hr.2]⟩

/-- A per-reader entropy cap in nats. The laws and alphabets may
depend on the requested precision. -/
def CommonBudget (b : ℝ) :=
  ∀ ε > (0 : ℝ), ∃ (U : Type) (_ : Fintype U) (μ : Law U), μ.H id ≤ b ∧
    ∀ n : Noise, fixedValue n μ μ < optimum n + ε

/-- The same laws work for the executable search. Each finite
implementation uses strictly less than the limiting price. -/
theorem common_achievable (e : 0 < ε) :
    ∃ (U : Type) (_ : Fintype U) (μ : Law U), μ.H id < reserveCost star.r ∧
      ∀ n : Noise, fixedValue n μ μ < optimum n + ε := by
  obtain ⟨N,a⟩ := exists_nat_gt (0.6 / ε)
  have np : 0 < (N:ℝ) := (by positivity : 0 < 0.6 / ε).trans a
  obtain ⟨A,_,α,h,_,_,g⟩ := common (Nat.cast_pos.mp np)
  refine ⟨A,inferInstance,α,h,fun n => sub_lt_iff_lt_add'.mp ((g n).trans ?_)⟩
  rw [mesh,mul_one_div,div_lt_iff₀ np,mul_comm]
  exact (div_lt_iff₀ e).mp a

/-- A smaller budget fails by a uniform positive amount at one
of finitely many rational noises strictly above the crossing. -/
theorem common_obstruction (low : b < reserveCost star.r) :
    ∃ s : Finset Noise, (∀ n ∈ s, (∃ q : ℚ, n.p = q) ∧ star.p < n.p) ∧
      ∃ η > (0 : ℝ), ∀ {U : Type} [Fintype U] (μ : Law U), μ.H id ≤ b →
        ∃ n ∈ s, optimum n + η ≤ fixedValue n μ μ := by
  obtain ⟨δ,d,w⟩ := window_floor peak_mem low
  obtain ⟨s,sub,η,h,g⟩ := finite_window d
  refine ⟨s,sub,η,h,?_⟩
  intro U _ μ budget
  by_contra! miss
  exact budget.not_gt (w μ (g μ miss))

theorem common_minimum : IsLeast {b | CommonBudget b} (reserveCost star.r) := by
  constructor
  · intro ε e
    obtain ⟨A,i,α,h,k⟩ := common_achievable e
    exact ⟨A,i,α,h.le,k⟩
  intro b hb
  by_contra! low
  obtain ⟨_,_,η,h,g⟩ := common_obstruction low
  obtain ⟨_,_,μ,budget,good⟩ := hb η h
  obtain ⟨n,_,gap⟩ := g μ budget
  exact gap.not_gt (good n)

theorem common_iff : CommonBudget b ↔ reserveCost star.r ≤ b := by
  refine ⟨fun h => common_minimum.2 h,?_⟩
  intro le ε e
  obtain ⟨A,i,α,h,k⟩ := common_achievable e
  exact ⟨A,i,α,h.le.trans le,k⟩

/-- Being asymptotically optimal at each rational noise already
forces the entropy bound. This allows unbounded alphabet sizes. -/
theorem common_eventually {ι : Type*} {l : Filter ι} {U : ι → Type} [∀ i, Fintype (U i)]
    (μ : ∀ i, Law (U i))
    (pointwise : ∀ n : Noise, (∃ q : ℚ, n.p = q) → star.p < n.p →
      Tendsto (fun i => fixedValue n (μ i) (μ i)) l (𝓝 (optimum n)))
    (low : b < reserveCost star.r) : ∀ᶠ i in l, b < (μ i).H id := by
  obtain ⟨δ,d,w⟩ := window_floor peak_mem low
  obtain ⟨η,h,g⟩ := window_needed d
  filter_upwards [rational_samples.uniform μ μ pointwise η h] with i hi
  exact w _ (g _ hi)

end Rati.Condensation.NoisyParity.Masks.Stability
