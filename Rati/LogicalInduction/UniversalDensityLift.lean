/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDensity
import Rati.LogicalInduction.UniversalDictionaryLift
import Rati.LogicalInduction.UniversalFuture

/-!
# Recovering safe forecasts from approximate portfolios

For each ticket separately, reserve a positive fraction of its gain to
pay for the residual spread. Any strict increase in the gross factor
suffices. The approximation date and the hedge may depend on the ticket.
No common date of accurate representation for all claims is needed.
-/

namespace Rati.LogicalInduction.Universal.Dictionary

variable {Φ World R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {books : ι → Portfolio Φ R}
  {Z : Market ι R} {D K L : R} {m n : ℕ}

/-- A positive ticket gain `g` permits an approximation error of
`g / (D * (K + 1)) - g / L`. A zero-gain ticket needs no hedge. -/
theorem Dense.covers (dense : Dense W eval books)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (keep : PersistsAt W eval m D) (pos : 0 < D)
    (deep : ∀ i ≥ n, Centered (W.atDay i) (payoff eval books) (Z i) K)
    (nn : 0 ≤ K) (slack : D * (K + 1) < L) : Covers W eval m L (hedged W eval books Z) := by
  intro t
  let g := value (eval t.winner) t.shares - t.floor
  have gain : 0 ≤ g := sub_nonneg.mpr (t.valid _ t.possible)
  rcases gain.eq_or_lt with zero | win
  · refine ⟨t.day, fun i hi => ⟨0, fun w hw => ?_⟩⟩
    change value _ 0 - value _ 0 ≤ value (eval w) t.shares - (t.floor + g / L)
    simpa [← zero] using t.valid w (W.anti hi hw)
  obtain ⟨B, high⟩ := cap _ t.late _ trivial _ t.valid
  have width : Spread (W.atDay t.day) eval t.shares |B - t.floor| :=
    fun _ hw _ hv => (sub_le_sub (high _ hw) (t.valid _ hv)).trans (le_abs_self _)
  let δ := g / (D * (K + 1)) - g / L
  have small : 0 < δ := sub_pos.mpr (div_lt_div_of_pos_left win (by positivity) slack)
  obtain ⟨j, late, u, residual⟩ := dense _ _ _ (abs_nonneg _) width _ small
  refine ⟨max j n, fun i hi => ⟨u, fun w hw => ?_⟩⟩
  have le := (le_max_left ..).trans hi
  let b := t.floor - (value (eval w) t.shares - value (payoff eval books w) u + δ)
  have gap (v) (hv : v ∈ W.atDay i) :
      value (eval v) t.shares - t.floor ≤ value (payoff eval books v) u - b := by
    have diff := residual v (W.anti le hv) w (W.anti le hw)
    simp only [sub_eq_add_neg, value_add, value_neg, value_combination] at diff
    unfold b payoff
    linarith
  have low (v) (hv : v ∈ W.atDay i) : b ≤ value (payoff eval books v) u :=
    sub_nonneg.mp ((sub_nonneg.mpr (t.valid v (W.anti (late.trans le) hv))).trans (gap v hv))
  have upper (v) (hv : v ∈ W.atDay i) :
      value (eval v) t.shares ≤ (K + 1) * (value (Z i) u - b) + t.floor :=
    sub_le_iff_le_add.mp ((gap v hv).trans
      (centered_floor_iff.mp (deep i ((le_max_right ..).trans hi)) _ _ low v hv))
  have bound := keep _ t.late _ (late.trans le) _ _ _ t.valid upper _ t.possible
  rw [add_sub_cancel_right, ← mul_assoc, mul_comm, ← div_le_iff₀ (by positivity)] at bound
  change _ ≤ value (eval w) t.shares - (t.floor + g / L)
  change g / (D * (K + 1)) ≤ value (Z i) u - b at bound
  unfold b δ at bound
  linarith

variable [Archimedean R]

/-- Prescribe any safe forecast on the books. The full market recovers
it up to asymptotically negligible error on all bounded book positions. -/
theorem Dense.lift_of_approx (dense : Dense W eval books)
    (approx : ∀ C : QuoteCone Φ R, Coherent C → Decides C →
      ∀ m, (∀ i ≥ m, Valid C (W.atDay i) eval) → Approximable W eval m C)
    (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) (keep : Persists W eval)
    (safe : IsLogicalInductorStream W (payoff eval books) Set.univ Z) :
    ∃ P, IsLogicalInductorStream W eval Set.univ P ∧
      Approaches W (payoff eval books) (read P books) Z := by
  obtain ⟨m, D, one, persist⟩ := keep
  obtain ⟨n, K, k, deep⟩ := depth_of_li safe
  have nn := zero_le_one.trans k
  have okZ (i) (hi : n ≤ i) : Respects (W.atDay i) (payoff eval books) (Z i) :=
    (deep i hi).respects nn (Within.refl _ _ _ (by positivity))
  obtain ⟨C, sub, ok, tc⟩ := (coherent_hedged live okZ).decide
  have follows := (variation_of_li safe).follows live (ok.pull books) (restrict_hedged sub)
  have pos := zero_lt_one.trans_le one
  have cover : Covers W eval m (D * (K + 1) + 1) C := fun t => sub
    (dense.covers (fun i _ => cap i) persist pos deep nn (by linarith) t)
  have bound : 1 ≤ D * (K + 1) + 1 := le_add_of_nonneg_left (by positivity)
  refine lift_of_followed live cap ⟨ok, tc, m, _, bound, cover, ?_⟩ follows
  exact approx C ok tc m (fun i hi => cover.valid ok (zero_lt_one.trans_le bound) hi (live i))

theorem Dense.lift (dense : Dense W eval books) (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) (keep : Persists W eval)
    (safe : IsLogicalInductorStream W (payoff eval books) Set.univ Z) :
    ∃ P, IsLogicalInductorStream W eval Set.univ P ∧
      Approaches W (payoff eval books) (read P books) Z :=
  dense.lift_of_approx (fun _ ok tc _ valid i hi here _ pos =>
    ok.approximate tc access (valid i hi) here pos) live cap keep safe

/-- Persistence and finite upside must still be checked on the full
language. All remaining existence tests can use the smaller market. -/
theorem Dense.exists_iff (dense : Dense W eval books) (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ n, (W.atDay n).Nonempty) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧ Persists W eval ∧
      ∃ Z, IsLogicalInductorStream W (payoff eval books) Set.univ Z := by
  refine ⟨fun ⟨P, safe⟩ => ⟨(unrestricted_iff.mp safe).1,
    persists_of_safe safe, _, safe_read safe books⟩, ?_⟩
  rintro ⟨cap, keep, Z, safe⟩
  obtain ⟨P, h, _⟩ := dense.lift access live cap keep safe
  exact ⟨P, h⟩

/-- Agreement transfers from the dictionary even without access to
arbitrary price cuts on the original claims. -/
theorem Dense.consensus (dense : Dense W eval books)
    (live : ∀ n, (W.atDay n).Nonempty) (all : Consensus W (payoff eval books)) :
    Consensus W eval := fun _ _ p q => dense.determines live _ _ p q
      (all _ _ (safe_read p books) (safe_read q books))

theorem Dense.consensus_iff (dense : Dense W eval books) (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) (keep : Persists W eval) :
    Consensus W eval ↔ Consensus W (payoff eval books) := by
  refine ⟨?_, dense.consensus live⟩
  intro all Y Z safeY safeZ
  obtain ⟨P, p, hy⟩ := dense.lift access live cap keep safeY
  obtain ⟨Q, q, hz⟩ := dense.lift access live cap keep safeZ
  exact hy.symm.trans ((approaches_read (all _ _ p q) books).trans hz)

end Rati.LogicalInduction.Universal.Dictionary
