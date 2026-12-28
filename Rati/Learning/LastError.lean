/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PrefixEvent

/-!
# From marginal error probabilities to the time of the last mistake

The events may be strongly dependent. Upper bounds use only a union
bound over all future checks. Lower bounds need just one check.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

namespace PrefixEvent

variable {E : Type*} [Fintype E] {p : ProbDist E ℝ} {P : PrefixEvent E}

/-- Failures become exponentially unlikely. -/
def Exponential (P : PrefixEvent E) (p : ProbDist E ℝ) : Prop :=
  ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, (p.iid n).chance (fun w => ¬ P n w) ≤ b^n

theorem Exponential.mono {Q : PrefixEvent E} (h : P.Exponential p) (hl : ∀ n w, P n w → Q n w) :
    Q.Exponential p := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with n hn
  refine le_trans ?_ hn
  exact chance_mono _ fun w => mt (hl n w)

/-- Some failure occurs at time `n` or later. -/
def laterFailure (P : PrefixEvent E) (n : ℕ) : Set (ℕ → E) :=
  {x | ∃ k ≥ n, ¬ P k (samplePrefix k x)}

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem laterFailure_ge (P : PrefixEvent E) (p : ProbDist E ℝ) (n : ℕ) :
    (p.iid n).chance (fun w => ¬ P n w) ≤ p.stream.real (P.laterFailure n) := by
  rw [← prefix_chance_real]
  exact measureReal_mono fun _ hx => ⟨n,le_rfl,hx⟩

theorem laterFailure_le {n : ℕ} {b : ℕ → ℝ} (hs : Summable b)
    (h : ∀ k ≥ n, (p.iid k).chance (fun w => ¬ P k w) ≤ b k) :
    p.stream.real (P.laterFailure n) ≤ ∑' j, b (j+n) := by
  refine le_trans ?_ (p.checks_le (sizes := fun j => j+n)
    (Q := fun j w => ¬ P (j+n) w) ((summable_nat_add_iff n).mpr hs)
    (fun j => h (j+n) (Nat.le_add_left _ _)))
  refine measureReal_mono ?_
  rintro x ⟨k,hk,hk'⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨j,hk'⟩

/-- At exponential scale, testing a single time and testing for any
later mistake have exactly the same answer. -/
theorem exponential_iff_later (P : PrefixEvent E) (p : ProbDist E ℝ) :
    P.Exponential p ↔ ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      p.stream.real (P.laterFailure n) ≤ b^n := by
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨c,hc,hc'⟩ := exists_between hb.2
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    have hs := hasSum_geometric_of_lt_one hb.1.le hb.2
    refine ⟨c,⟨hb.1.trans hc,hc'⟩,?_⟩
    filter_upwards [eventually_ge_atTop N,smaller_powers (c := (1-b)⁻¹) hb.1.le hc]
      with n hn hl
    apply le_trans (laterFailure_le (P := P) (p := p) hs.summable
      (fun k hk => hN k (hn.trans hk)))
    simp only [pow_add,tsum_mul_right,hs.tsum_eq]
    exact hl.le
  rintro ⟨b,hb,h⟩
  exact ⟨b,hb,h.mono fun n hn => (P.laterFailure_ge p n).trans hn⟩

theorem Exponential.eventually (h : P.Exponential p) :
    ∀ᵐ x ∂p.stream, ∀ᶠ n in atTop, P n (samplePrefix n x) := by
  obtain ⟨_,hb,ht⟩ := h
  have hs := summable_bound (summable_geometric_of_lt_one hb.1.le hb.2)
    (fun _ => chance_nonneg _ _) ht
  simpa only [not_not] using p.ae_prefix (P := fun n w => ¬ P n w) hs

theorem Exponential.ever (h : P.Exponential p) : p.stream.real P.ever = 1 := by
  have he : P.ever =ᵐ[p.stream] univ := by
    filter_upwards [h.eventually] with x hx
    exact ⟨fun _ => mem_univ _,fun _ => hx.exists⟩
  rw [measureReal_congr he,measureReal_def,measure_univ,ENNReal.toReal_one]

end PrefixEvent

end Rati.Learning.Classification
