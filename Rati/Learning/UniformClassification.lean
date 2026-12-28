/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.UniformNeighborhood
import Rati.Learning.ClassifierError

/-!
# Optimal uniform success from independent observations

Uniform success greater than `1/(m+1)` at any finite time is
equivalent to finite overlap of order at most `m`. In this case
`1/m` can be approached exponentially quickly.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {m : ℕ} {b : ℝ}

/-- Lists from a uniform neighborhood, followed by a fair guess. -/
theorem FiniteOverlap.exponential (h : FiniteOverlap K f m) (hm : 0 < m) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ N : ℕ, 0 < N → ∃ C : Rule (Fin N → E) A,
      UniformSuccess K f C ((1 - errorBound E N r) / m) := by
  classical
  obtain ⟨r,hr,S,hcard,hS⟩ := h.neighborhood
  refine ⟨r,hr,?_⟩
  intro N hN
  let : NeZero N := ⟨hN.ne'⟩
  let C := Rule.guess (fun w : Fin N → E => S (ProbDist.empirical w))
  refine ⟨C,fun θ => (div_le_iff₀' (Nat.cast_pos.mpr hm)).mpr ?_⟩
  apply C.accuracy (K θ) (f θ) hr
  intro w hw
  have ha := hS (ProbDist.empirical w) θ hw
  simp only [C,Rule.guess,ite_eq_left ha,← div_eq_mul_inv]
  exact (one_le_div (Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨_,ha⟩))).mpr (Nat.cast_le.mpr (hcard _))

theorem FiniteOverlap.eventually (h : FiniteOverlap K f m) (hm : 0 < m) (hb : b < 1 / (m : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∃ C : Rule (Fin N → E) A, UniformSuccess K f C b := by
  obtain ⟨r,hr,hrule⟩ := h.exponential hm
  have ht : Tendsto (fun N => (1 - errorBound E N r) / m) atTop (𝓝 (1 / (m : ℝ))) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (errorBound_tendsto E hr.1)).div_const (m : ℝ)
  filter_upwards [ht.eventually_const_le hb,eventually_gt_atTop 0] with N hN hpos
  obtain ⟨C,hC⟩ := hrule N hpos
  exact ⟨C,fun θ => hN.trans (hC θ)⟩

/-- A positive finite-sample margin above the next reciprocal forces
the full asymptotic guarantee at this reciprocal. -/
theorem uniform_iff (K : Channel Θ E ℝ) (f : Θ → A) (hm : 0 < m) :
    (∃ (N : ℕ) (C : Rule (Fin N → E) A) (b : ℝ),
      1 / ((m : ℝ) + 1) < b ∧ UniformSuccess K f C b) ↔ FiniteOverlap K f m := by
  constructor
  · rintro ⟨N,C,b,hb,h⟩
    exact h.overlap hb
  intro h
  obtain ⟨b,hb,hle⟩ := exists_between (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hm)
    (show (m : ℝ) < (m : ℝ) + 1 from lt_add_one _))
  obtain ⟨N,C,hC⟩ := (h.eventually hm hle).exists
  exact ⟨N,C,b,hb,hC⟩

end Rati.Learning.Classification
