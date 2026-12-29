/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPacking
import Rati.LogicalInduction.UniversalAffine

/-!
# How much can a quote change?

Measure displacement on a portfolio in units of its current payoff range.
The exact radius in which every new quote pays at least every certified
floor is the reciprocal of the gross capital bound. Testing shifts parallel
to differences of possible payoffs already suffices. There is no topology
on the claim type, no attainment hypothesis, and no need to take suprema.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

/-- Change at most `e` per unit of payoff range. Constant portfolios must
keep their price, including linear relations between distinct claims. -/
def Within (s : Set World) (eval : World → Φ → R) (p p' : Φ → R) (e : R) : Prop :=
  ∀ (q : Portfolio Φ R) (d : R), 0 ≤ d → Spread s eval q d →
    |value p q - value p' q| ≤ e * d

/-- A possible one-day quote must respect all certified floors.
This condition is vacuous on a day with no remaining world. -/
def Respects (s : Set World) (eval : World → Φ → R) (p : Φ → R) : Prop :=
  ∀ (q : Portfolio Φ R) (b : R), (∀ v ∈ s, b ≤ value (eval v) q) →
    s.Nonempty → b ≤ value p q

theorem Within.refl (s : Set World) (eval : World → Φ → R) (p : Φ → R) (nn : 0 ≤ e) :
    Within s eval p p e := by
  intro q d hd _
  simpa using mul_nonneg nn hd

omit [IsStrictOrderedRing R] in
theorem Within.symm (h : Within s eval p p' e) : Within s eval p' p e := by
  intro q d hd width
  rw [abs_sub_comm]
  exact h q d hd width

theorem Within.mono (h : Within s eval p p' e) (le : e ≤ ε) : Within s eval p p' ε :=
  fun q d hd width => (h q d hd width).trans (mul_le_mul_of_nonneg_right le hd)

theorem Within.trans (h : Within s eval p p' e) (h' : Within s eval p' p'' ε) :
    Within s eval p p'' (e + ε) := by
  intro q d hd width
  rw [add_mul]
  exact (abs_sub_le _ (value p' q) _).trans (add_le_add (h q d hd width) (h' q d hd width))

/-- Perturb along a difference of two payoff vectors. -/
theorem within_shift {v w : World} (hv : v ∈ s) (hw : w ∈ s) (nn : 0 ≤ e) :
    Within s eval p (p + e • (eval v - eval w)) e := by
  intro q d _ width
  rw [value_add_left, value_smul_left, value_sub_left, sub_add_cancel_left, abs_neg,
    abs_mul, abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [width w hw v hv], width v hv w hw⟩) nn

theorem Centered.respects (center : Centered s eval p K) (hk : 0 ≤ K)
    (near : Within s eval p p' (1 / (K + 1))) : Respects s eval p' := by
  rintro q b lo ⟨w, hw⟩
  let d := (K+1) * (value p q - b)
  have bound (v : World) (hv : v ∈ s) : value (eval v) q - b ≤ d :=
    centered_floor_iff.mp center q b lo v hv
  have hd := (sub_nonneg.mpr (lo w hw)).trans (bound w hw)
  have wide : Spread s eval q d :=
    fun v hv u hu => (sub_le_sub_left (lo u hu) _).trans (bound v hv)
  have cost := (abs_le.mp (near _ _ hd wide)).2
  rw [show 1 / (K + 1) * d = value p q - b from by
    unfold d
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), one_mul]] at cost
  linarith

/-- Only the shifts `(eval v - eval w)/(K+1)` are needed for necessity.
A violating ticket raises its own floor by a fixed amount. Iterating
contradicts its actual payoff, even if the original floor was slack. -/
theorem centered_of_shifts [Archimedean R] (hk : 0 ≤ K)
    (shifts : ∀ v ∈ s, ∀ w ∈ s, Respects s eval (p + (1 / (K + 1)) • (eval v - eval w))) :
    Centered s eval p K := by
  rw [centered_floor_iff]
  intro q b lo w hw
  by_contra! bad
  let a := value (eval w) q - b - (K+1)*(value p q - b)
  have ha : 0 < a := sub_pos.mpr bad
  have high (n : ℕ) (v : World) (hv : v ∈ s) : b + n * a ≤ value (eval v) q := by
    induction n generalizing v with
    | zero => simpa using lo v hv
    | succ n ih =>
      have h := shifts v hv w hw q _ ih ⟨w, hw⟩
      rw [value_add_left, value_smul_left, value_sub_left, ← sub_le_iff_le_add',
        one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
      rw [Nat.cast_succ, add_mul, one_mul]
      have hp : 0 ≤ n * a * K := by positivity
      unfold a at *
      linarith
  obtain ⟨n, hn⟩ := Archimedean.arch (value (eval w) q - b + 1) ha
  rw [nsmul_eq_mul] at hn
  linarith [high n w hw]

/-- The exact robust radius of a one-day quote. A price at the edge
of this ball need only respect floors. It may have zero depth margin. -/
theorem radius_iff [Archimedean R] (hk : 0 ≤ K) :
    Centered s eval p K ↔ ∀ p', Within s eval p p' (1 / (K + 1)) → Respects s eval p' := by
  refine ⟨fun h _ => h.respects hk, fun h => centered_of_shifts hk ?_⟩
  exact fun _ hv _ hw => h _ (within_shift hv hw (by positivity))

/-- Errors spend the reciprocal of gross capital additively. -/
theorem Centered.transfer [Archimedean R] (center : Centered s eval p K) (hk : 0 ≤ K)
    (near : Within s eval p p' e) (hl : 0 ≤ L)
    (room : e + 1 / (L + 1) ≤ 1 / (K + 1)) : Centered s eval p' L :=
  (radius_iff hl).mpr fun _ h => center.respects hk ((near.trans h).mono room)

end Rati.LogicalInduction.Universal
