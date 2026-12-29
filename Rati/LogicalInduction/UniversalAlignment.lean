/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalChanges

/-!
# Learning a safe price by controlling changes and a single offset

If two prices have finite variation, their future absolute agreement
on each fixed bounded portfolio bounds their current difference by the
remaining variation, in units of today's range. One of them may be a
candidate learner with no established feasibility or capital bound.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

variable [Archimedean R]

/-- Safety transfers from a single witness by checking finite
variation and ordinary absolute agreement on fixed portfolios. -/
theorem Agree.safe (agree : Agree W eval P Q) (live : ∀ n, (W.atDay n).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) (qv : FiniteVariation W eval Q) :
    IsLogicalInductorStream W eval Set.univ Q := by
  obtain ⟨cap, ⟨i, K, one, center⟩, pv⟩ := unrestricted_iff.mp safe
  obtain ⟨j, _, deep⟩ := (agree.approaches live pv qv).depth (zero_le_one.trans one)
    center (show K < K+1 by linarith)
  exact unrestricted_iff.mpr ⟨cap, ⟨j, _, by linarith, deep⟩, qv⟩

theorem Consensus.agree_iff (all : Consensus W eval) (live : ∀ n, (W.atDay n).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    IsLogicalInductorStream W eval Set.univ Q ↔ Agree W eval P Q ∧ FiniteVariation W eval Q :=
  ⟨fun h => ⟨(approaches_iff live safe h).mp (all _ _ safe h), variation_of_li h⟩,
    fun h => h.1.safe live safe h.2⟩

/-- One comparison per claim and tolerance, on arbitrarily late dates.
There need be no simultaneous observation of two claims. -/
def Revisits (P Q : Market Φ R) : Prop :=
  ∀ (x : Φ) (ε : R), 0 < ε → ∀ m, ∃ n ≥ m, |P n x - Q n x| ≤ ε

/-- The nonuniform visits force ordinary convergence, without assuming
either process is feasible. -/
theorem Revisits.converges (visit : Revisits P Q) (live : ∀ n, (W.atDay n).Nonempty)
    (pv : FiniteVariation W eval P) (qv : FiniteVariation W eval Q)
    (x : Φ) {b : R} (bound : ∀ w ∈ W.atDay m, |eval w x| ≤ b) (ε : R) (pos : 0 < ε) :
    ∃ a, ∀ i ≥ a, |P i x - Q i x| ≤ ε := by
  let d := 2 * |b| + 1
  have hd : 0 < d := by unfold d; positivity
  have width : Spread (W.atDay m) eval (Finsupp.single x 1) d := by
    intro w hw v hv
    simp only [value_single, one_mul]
    unfold d
    linarith [(abs_le.mp (bound w hw)).2, (abs_le.mp (bound v hv)).1, le_abs_self b]
  have small := div_pos (show 0 < ε/3 by positivity) hd
  obtain ⟨s, sm, p⟩ := pv.small m small
  obtain ⟨t, _, r⟩ := qv.small m small
  refine ⟨max s t, fun i hi => ?_⟩
  obtain ⟨j, ij, near⟩ := visit x (ε/3) (by positivity) i
  have wi := width.mono (W.anti (show m ≤ i by omega))
  have pl := (p.later (show s ≤ i by omega)).distance ij (live j) hd wi
  have ql := (r.later (show t ≤ i by omega)).distance ij (live j) hd wi
  simp only [value_single, one_mul, mul_div_cancel₀ _ hd.ne', abs_le] at pl ql
  rw [abs_le] at near ⊢
  constructor <;> linarith

theorem Revisits.agree (visit : Revisits P Q) (live : ∀ n, (W.atDay n).Nonempty)
    (bounded : ∀ x, ∃ m, ∃ b : R, ∀ w ∈ W.atDay m, |eval w x| ≤ b)
    (pv : FiniteVariation W eval P) (qv : FiniteVariation W eval Q) :
    Agree W eval P Q := by
  have conv (x : Φ) (ε : R) (pos : 0 < ε) : ∃ a, ∀ i ≥ a, |P i x - Q i x| ≤ ε := by
    obtain ⟨_, _, cap⟩ := bounded x
    exact visit.converges live pv qv x cap ε pos
  intro m q _ ε pos
  obtain ⟨a, near⟩ := portfolio_of_claims conv q ε pos
  exact ⟨max m a, le_max_left .., near _ (le_max_right ..)⟩

omit [Archimedean R] in
theorem Approaches.revisits (near : Approaches W eval P Q)
    (bounded : ∀ x, ∃ m, ∃ b : R, ∀ w ∈ W.atDay m, |eval w x| ≤ b) :
    Revisits P Q := by
  intro x ε pos m
  obtain ⟨_, _, cap⟩ := bounded x
  obtain ⟨n, test⟩ := near.claim x cap ε pos
  exact ⟨max m n, le_max_left .., test _ (le_max_right ..)⟩

/-- A criterion based on observations of individual scalar quotes.
All variation is still measured in units of portfolio payoff ranges. -/
theorem Consensus.visits_iff (all : Consensus W eval) (live : ∀ n, (W.atDay n).Nonempty)
    (bounded : ∀ x, ∃ m, ∃ b : R, ∀ w ∈ W.atDay m, |eval w x| ≤ b)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    IsLogicalInductorStream W eval Set.univ Q ↔ Revisits P Q ∧ FiniteVariation W eval Q :=
  ⟨fun h => ⟨(all _ _ safe h).revisits bounded, variation_of_li h⟩,
    fun h => (h.1.agree live bounded (variation_of_li safe) h.2).safe live safe h.2⟩

end Rati.LogicalInduction.Universal
