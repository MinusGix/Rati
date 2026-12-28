/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ConfidenceRegion
import Rati.Learning.ConfidenceSequence
import Rati.Learning.DyadicStream

/-!
# One confidence sequence resolves every locally finite menu

Inspect the data at the doubling times, carrying the most recent set
forward in between. At every limit law admitting a local list of size
`m`, the probability that the set has more than `m` possibilities is
eventually exponentially small. The list size need not be specified in
advance.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {p : ProbDist E ℝ} {δ : ℝ} {m : ℕ}

namespace Dyadic

def check (K : Channel Θ E ℝ) (f : Θ → A) (δ : ℝ) (j : ℕ)
    (w : Fin (2 ^ j) → E) : Set A :=
  nearBest K f (empirical w) (radius E δ j)

/-- The initial set is unrestricted. Later sets use near-optimal fits
to the most recent complete doubling sample. -/
def regions (K : Channel Θ E ℝ) (f : Θ → A) (δ : ℝ) : Regions E A :=
  hold univ (check K f δ)

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem confidence (K : Channel Θ E ℝ) (f : Θ → A) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    Confidence K f (regions K f δ) δ := by
  intro θ
  apply le_trans _ (simultaneous (K θ) hδ)
  refine measureReal_mono ?_
  rintro x ⟨n,hn⟩
  change f θ ∉ hold univ (check K f δ) n (samplePrefix n x) at hn
  by_cases h : n = 0
  · simp [hold,h] at hn
  rw [hold_prefix _ _ h] at hn
  exact ⟨Nat.log 2 n,le_of_not_gt fun hl => hn (mem_nearBest hl)⟩

/-- The same fixed menu works for every sufficiently late check except
on events whose probabilities decay exponentially. -/
theorem menu_tail (hδ : δ ∈ Ioc (0 : ℝ) 1) (h : LocalMenu K f p m)
    (hp : p.prob ∈ closure (range fun θ => (K θ).prob)) :
    ∃ s : Finset A, s.card ≤ m ∧ ∃ b ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ n in atTop, (p.iid n).chance (fun w =>
        ¬ ((regions K f δ n w).Nonempty ∧ regions K f δ n w ⊆ ↑s)) ≤ b^n := by
  obtain ⟨d,hd,s,hc,hs⟩ := h.nearBest hp
  obtain ⟨_,⟨u,_⟩,_⟩ := Metric.mem_closure_iff.mp hp d hd.1
  let : Nonempty Θ := ⟨u⟩
  obtain ⟨b,hb,he⟩ := errorBound_geometric E hd.1
  refine ⟨s,hc,Real.sqrt b,⟨Real.sqrt_pos.mpr hb.1,
    by simpa using Real.sqrt_lt_sqrt hb.1.le hb.2⟩,?_⟩
  apply hold_tail p univ (F := check K f δ)
    (P := fun t => ¬ (t.Nonempty ∧ t ⊆ ↑s)) hb
  have ht : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [ht.eventually he,(tendsto_radius E hδ.1).eventually_le_const hd.1]
    with j hj hr
  refine le_trans ?_ ((p.empirical_tail (2^j) hd).trans hj)
  apply chance_mono
  intro w hw
  exact le_of_not_gt fun hl =>
    hw ⟨nearBest_nonempty K f _ (radius_pos p hδ j),hs _ hl _ hr⟩

theorem short_tail (hδ : δ ∈ Ioc (0 : ℝ) 1) (h : LocalMenu K f p m)
    (hp : p.prob ∈ closure (range fun θ => (K θ).prob)) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (p.iid n).chance (fun w => ¬ Short m (regions K f δ n w)) ≤ b^n := by
  obtain ⟨s,hc,b,hb,hb'⟩ := menu_tail hδ h hp
  refine ⟨b,hb,?_⟩
  filter_upwards [hb'] with n hn
  refine le_trans ?_ hn
  apply chance_mono
  intro w hw h
  exact hw ⟨h.1,s,hc,h.2⟩

end Dyadic

end Rati.Learning.Classification
