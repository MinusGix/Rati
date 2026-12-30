/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.InspectionValue
import Rati.Learning.Minimax

/-!
# When can a noisy inspection justify its cost?

Within one public bin, the hidden state determines the advantage of
buying, the cost of inspection, and the law of the private observation.
Every paid decoder can be replaced by an uninformed coin precisely when
the observation laws for each opposed pair of states are close enough
in total variation. The replacement coin may depend on the decoder.
-/

namespace Rati.Bridge.InspectionChannel

open Rati.Learning InspectionValue

variable {I Y Z : Type} [Fintype Y] (g c : I → ℚ) (K : Channel I Y ℚ)

/-- Ex ante probability of buying in each state, before the observation. -/
def buy (h : Y → ℚ) (i : I) := (K i).expect h

def Dominated : Prop :=
  ∀ h : Y → ℚ, (∀ y, 0 ≤ h y ∧ h y ≤ 1) →
    ∃ p, (0 ≤ p ∧ p ≤ 1) ∧ Dominates g c (buy K h) p

theorem buy_bounds {h : Y → ℚ} (hh : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (i : I) :
    0 ≤ buy K h i ∧ buy K h i ≤ 1 := by
  constructor
  · exact ((K i).expect_const 0).symm.le.trans ((K i).expect_mono fun y => (hh y).1)
  · exact ((K i).expect_mono fun y => (hh y).2).trans_eq ((K i).expect_const 1)

theorem difference_le {h : Y → ℚ} (hh : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (i j : I) :
    buy K h i - buy K h j ≤ tvDist (K i) (K j) :=
  (le_abs_self _).trans (abs_expect_sub_le_tvDist _ _ h (fun y => (hh y).1) (fun y => (hh y).2))

/-- Buy on observations at least as likely under i as under j. -/
def event (i j : I) (y : Y) : ℚ := if K j y ≤ K i y then 1 else 0

theorem event_binary (i j : I) (y : Y) : event K i j y = 0 ∨ event K i j y = 1 := by
  unfold event
  split <;> simp

theorem event_attains (i j : I) :
    buy K (event K i j) i - buy K (event K i j) j = tvDist (K i) (K j) := by
  simp only [buy, ProbDist.expect, ← Finset.sum_sub_distrib, ← sub_mul, tvDist_eq_sum_pos,
    Finset.sum_filter]
  simp only [event, mul_ite, mul_one, mul_zero]

omit [Fintype Y] in
private theorem bounds {h : Y → ℚ} (bin : ∀ y, h y = 0 ∨ h y = 1) (y : Y) :
    0 ≤ h y ∧ h y ≤ 1 := by
  rcases bin y with eq | eq <;> simp [eq]

theorem dominated_iff [Finite I] (hc : ∀ i, 0 ≤ c i) :
    Dominated g c K ↔ ∀ i j, 0 < g i → g j < 0 →
      tvDist (K i) (K j) ≤ c i / g i + c j / (-g j) := by
  constructor
  · intro all i j hi hj
    have he := bounds (event_binary K i j)
    rw [← event_attains]
    exact (dominates_iff g c _ hc (buy_bounds K he)).mp (all _ he) i j hi hj
  · intro close h hh
    apply (dominates_iff g c _ hc (buy_bounds K hh)).mpr
    exact fun i j hi hj => (difference_le K hh i j).trans (close i j hi hj)

/-- A violating pair supplies both a deterministic decoder and a prior
under which it strictly beats every uninformed coin, including both
pure actions. The prior makes the two pure actions tie. -/
theorem witness [Fintype I] (i j : I) (hi : 0 < g i) (hj : g j < 0)
    (far : c i / g i + c j / (-g j) < tvDist (K i) (K j)) :
    ∃ μ : ProbDist I ℚ, μ.expect g = 0 ∧
      0 < μ.expect (gain g c (buy K (event K i j))) ∧ ∀ k, k ≠ i → k ≠ j → μ k = 0 := by
  rw [← event_attains] at far
  exact two_point g c _ i j hi hj far

/-- It suffices to compare deterministic decoders to the better pure
action in expectation under all priors. This gives statewise dominance
by a single coin for each randomized decoder. -/
theorem all_priors_iff [Fintype I] (hc : ∀ i, 0 ≤ c i) :
    Dominated g c K ↔
      ∀ (μ : ProbDist I ℚ) (h : Y → ℚ), (∀ y, h y = 0 ∨ h y = 1) →
        μ.expect (gain g c (buy K h)) ≤ max 0 (μ.expect g) := by
  constructor
  · intro all μ h bin
    exact (dominates_iff_priors g c _ hc (buy_bounds K (bounds bin))).mp (all h (bounds bin)) μ
  · intro all
    apply (dominated_iff g c K hc).mpr
    intro i j hi hj
    by_contra! far
    obtain ⟨μ, eq, pos, _⟩ := witness g c K i j hi hj far
    have bound := all μ _ (event_binary K i j)
    rw [eq, max_self] at bound
    exact pos.not_ge bound

/-- A uniform cap on the advantage of paid inspection over the better
pure action. The pairwise test uses no divisions by small gains. -/
theorem margin_iff [Fintype I] (hc : ∀ i, 0 ≤ c i) {δ : ℚ} (hδ : 0 ≤ δ) :
    (∀ h : Y → ℚ, (∀ y, 0 ≤ h y ∧ h y ≤ 1) → ∀ μ : ProbDist I ℚ,
        μ.expect (gain g c (buy K h)) ≤ max 0 (μ.expect g) + δ) ↔
      ∀ i j, 0 < g i → g j < 0 →
        g i * (-g j) * tvDist (K i) (K j) - (-g j) * c i - g i * c j ≤
          δ * (g i + (-g j)) := by
  constructor
  · intro cap i j hi hj
    have he := bounds (event_binary K i j)
    rw [← event_attains]
    exact (InspectionValue.margin_iff g c _ hc (buy_bounds K he) hδ).mp (cap _ he) i j hi hj
  · intro cap h hh
    apply (InspectionValue.margin_iff g c _ hc (buy_bounds K hh) hδ).mpr
    intro i j hi hj
    have le := mul_le_mul_of_nonneg_left (difference_le K hh i j) (mul_pos hi (neg_pos.mpr hj)).le
    linarith only [le, cap i j hi hj]

/-- With exact labels, only opposed states with different labels matter. -/
theorem label_iff [Finite I] [DecidableEq Y] (label : I → Y) (hc : ∀ i, 0 ≤ c i) :
    Dominated g c (Channel.ofDet label) ↔ ∀ i j, 0 < g i → g j < 0 → label i ≠ label j →
      1 ≤ c i / g i + c j / (-g j) := by
  rw [dominated_iff _ _ _ hc]
  constructor
  · intro close i j hi hj diff
    have sep := event_sub_le_tvDist (Channel.ofDet (R := ℚ) label i)
      (Channel.ofDet label j) {label i}
    simp only [Finset.sum_singleton, Channel.ofDet_apply, ite_eq_right diff, sub_zero] at sep
    exact sep.trans (close i j hi hj)
  · intro close i j hi hj
    by_cases same : label i = label j
    · change tvDist (ProbDist.dirac (label i)) (ProbDist.dirac (label j)) ≤ _
      rw [same, tvDist_self]
      exact add_nonneg (div_nonneg (hc i) hi.le) (div_nonneg (hc j) (neg_nonneg.mpr hj.le))
    · exact (tvDist_le_one _ _).trans (close i j hi hj same)

/-- Every decoder after postprocessing can be simulated on the original
observation, preserving the entire vector of purchase probabilities. -/
theorem buy_comp [Fintype Z] (G : Channel Y Z ℚ) (h : Z → ℚ) :
    buy (G.comp K) h = buy K (buy G h) :=
  funext fun i => (K i).expect_bind G.kernel h

/-- Postprocessing cannot turn a dominated inspection into a useful
one at the same cost. -/
theorem garbled [Fintype Z] {L : Channel I Z ℚ}
    (less : K.BlackwellDominates L) (old : Dominated g c K) : Dominated g c L := by
  obtain ⟨G, rfl⟩ := less
  intro h hh
  rw [buy_comp]
  exact old _ (buy_bounds G hh)

end Rati.Bridge.InspectionChannel
