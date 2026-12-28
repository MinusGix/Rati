/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ListRecovery
import Rati.Learning.SampleStream

/-!
# Learning on one infinite sequence of observations

A sequence of lists can eventually include the correct answer on almost
every stream exactly when finite-sample decisions can eventually beat
the next reciprocal. The probability-one event is allowed to depend on
the population.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

open ProbDist

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A} {m : ℕ}
  {g : ℕ → ℝ}

/-- Use one fresh prefix of the same stream at each sample size. -/
def Recovers [MeasurableSpace E] (K : Channel Θ E ℝ) (f : Θ → A)
    (L : Reports E (Finset A)) : Prop :=
  ∀ θ, ∀ᵐ x ∂(K θ).stream, ∀ᶠ n in atTop, f θ ∈ L n (samplePrefix n x)

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem recovers_of_summable {L : Reports E (Finset A)}
    (h : ∀ θ, Summable fun n => ((K θ).iid n).chance (fun w => f θ ∉ L n w)) :
    Recovers K f L := by
  intro θ
  simpa using (K θ).ae_prefix (P := fun n w => f θ ∉ L n w) (h θ)

theorem Recovers.beats {L : Reports E (Finset A)} (h : Recovers K f L)
    (hm : 0 < m) (hc : ∀ n w, (L n w).card ≤ m) : Beats K f m := by
  refine ⟨fun n => Rule.guess (L n),fun θ => ?_⟩
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht : (m : ℝ) * (1 / (m + 1 : ℝ)) < 1 := by
    rw [← mul_div_assoc,mul_one]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have ht' := (K θ).tendsto_chance (P := fun n w => f θ ∈ L n w) (h θ)
  filter_upwards [ht'.eventually (Ioi_mem_nhds ht)] with n hn
  exact (mul_lt_mul_iff_right₀ hp).mp
    (lt_of_lt_of_le hn (Rule.guess_bound _ (hc n) _ _))

theorem pointwise_iff_recovers (K : Channel Θ E ℝ) (f : Θ → A) (hm : 0 < m) :
    Beats K f m ↔ ∃ L : Reports E (Finset A), (∀ n w, (L n w).card ≤ m) ∧
      Recovers K f L := by
  refine ⟨fun h => ?_,fun ⟨_,hc,h⟩ => h.beats hm hc⟩
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨L,hc,hL⟩ := h.weighted_lists ht sqrt_sublinear
  exact ⟨L,hc,recovers_of_summable
    (fun θ => (hL θ).summable (fun _ => chance_nonneg _ _) ht)⟩

theorem pointwise_iff_weighted_lists (K : Channel Θ E ℝ) (f : Θ → A) (hm : 0 < m)
    (hinf : Tendsto g atTop atTop)
    (hsub : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) :
    Beats K f m ↔ ∃ L : Reports E (Finset A), (∀ n w, (L n w).card ≤ m) ∧
      ∀ θ, WeightedErrors g fun n => ((K θ).iid n).chance (fun w => f θ ∉ L n w) := by
  refine ⟨fun h => h.weighted_lists hinf hsub,fun ⟨L,hc,hL⟩ => ?_⟩
  exact (pointwise_iff_recovers K f hm).mpr ⟨L,hc,recovers_of_summable
    (fun θ => (hL θ).summable (fun _ => chance_nonneg _ _) hinf)⟩

end Rati.Learning.Classification
