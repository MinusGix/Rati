/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalAgreement
import Rati.LogicalInduction.UniversalAffine

/-!
# Bounded directions through safe markets

A quote direction has uniformly bounded size in units of payoff spread
on some tail, and finite variation in the same units. It can be added
to any unrestricted safe market at every sufficiently small positive
or negative scale. With live days, the difference of any two safe
markets is such a direction. This makes consensus a question about the
evidence alone, once one safe market exists.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {W : WorldStream World} {eval : World → Φ → R} {P Q H : Market Φ R}
    {s : Set World} {p p' : Φ → R} {c d V B : R} {m : ℕ}

/-- A direction uses the same spread test as a price displacement, but
its quotes need not be safe prices in their own right. -/
def Direction (W : WorldStream World) (eval : World → Φ → R) (H : Market Φ R) : Prop :=
  (∃ m : ℕ, ∃ D : R, 0 ≤ D ∧ ∀ i ≥ m, Within (W.atDay i) eval 0 (H i) D) ∧
    FiniteVariation W eval H

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem value_zero_left (q : Portfolio Φ R) : value (0 : Φ → R) q = 0 := by
  simp [value, Finsupp.sum]

omit [IsStrictOrderedRing R] in
theorem within_sub_iff :
    Within s eval 0 (p' - p) d ↔ Within s eval p p' d := by
  simp only [Within, value_zero_left, value_sub_left, zero_sub, neg_sub]

theorem Within.tilt (bound : Within s eval 0 p' d) (p : Φ → R) (c : R) :
    Within s eval p (p + c • p') (|c| * d) := by
  intro q t ht width
  have le := bound q t ht width
  rw [value_zero_left, zero_sub, abs_neg] at le
  rw [value_add_left, value_smul_left, sub_add_cancel_left, abs_neg, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left le (abs_nonneg c)

theorem VariationAt.add_smul (base : VariationAt W eval P m V)
    (var : VariationAt W eval H m B) (c : R) :
    VariationAt W eval (P + c • H) m (V + |c| * B) := by
  intro n hn live T width
  have step (i : ℕ) : |tick (P + c • H) i (T i)| ≤
      |tick P i (T i)| + |c| * |tick H i (T i)| := by
    have eq : tick (P + c • H) i (T i) = tick P i (T i) + c * tick H i (T i) := by
      simp only [tick, Pi.add_apply, Pi.smul_apply, value_add_left, value_smul_left]
      ring
    rw [eq, ← abs_mul]
    exact abs_add_le ..
  refine le_trans (Finset.sum_le_sum fun i _ => step i) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (base n hn live T width)
    (mul_le_mul_of_nonneg_left (var n hn live T width) (abs_nonneg c))

theorem FiniteVariation.add_smul (base : FiniteVariation W eval P)
    (var : FiniteVariation W eval H) (c : R) :
    FiniteVariation W eval (P + c • H) := by
  obtain ⟨m, V, p⟩ := base
  obtain ⟨n, B, h⟩ := var
  exact ⟨max m n, _, (p.later (le_max_left ..)).add_smul (h.later (le_max_right ..)) c⟩

theorem FiniteVariation.sub (base : FiniteVariation W eval P)
    (var : FiniteVariation W eval H) : FiniteVariation W eval (P - H) := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using base.add_smul var (-1)

theorem Direction.add_smul (base : Direction W eval P) (dir : Direction W eval H) (c : R) :
    Direction W eval (P + c • H) := by
  refine ⟨?_, base.2.add_smul dir.2 c⟩
  obtain ⟨m, D, hd, p⟩ := base.1
  obtain ⟨n, E, he, h⟩ := dir.1
  refine ⟨max m n, D + |c| * E, by positivity, fun i hi => ?_⟩
  exact (p i ((le_max_left ..).trans hi)).trans ((h i ((le_max_right ..).trans hi)).tilt _ c)

theorem Direction.smul (dir : Direction W eval H) (c : R) : Direction W eval (c • H) := by
  simpa only [sub_smul, one_smul, add_sub_cancel] using dir.add_smul dir (c - 1)

omit [IsStrictOrderedRing R] in
theorem approaches_sub_iff : Approaches W eval 0 (Q - P) ↔ Approaches W eval P Q := by
  simp only [Approaches, NearOn, Pi.zero_apply, Pi.sub_apply, within_sub_iff]

/-- A fixed nonzero change of scale leaves vanishing unchanged. -/
theorem approaches_tilt_iff (nz : c ≠ 0) :
    Approaches W eval P (P + c • H) ↔ Approaches W eval 0 H := by
  have pos := abs_pos.mpr nz
  constructor
  · intro close ε he
    obtain ⟨m, cap⟩ := close _ (mul_pos pos he)
    refine ⟨m, fun i hi q d hd width => ?_⟩
    have h := cap i hi q d hd width
    rw [Pi.add_apply, Pi.smul_apply, value_add_left, value_smul_left,
      sub_add_cancel_left, abs_neg, abs_mul, mul_assoc] at h
    rw [Pi.zero_apply, value_zero_left, zero_sub, abs_neg]
    exact le_of_mul_le_mul_left h pos
  · intro close ε he
    obtain ⟨m, cap⟩ := close _ (div_pos he pos)
    refine ⟨m, fun i hi => ?_⟩
    have h := (cap i hi).tilt (P i) c
    rwa [mul_div_cancel₀ _ pos.ne'] at h

variable [Archimedean R]

/-- With a live payoff set, the difference of safe prices costs at most
one spread on every sufficiently late date. -/
theorem direction_of_safe (live : ∀ i, (W.atDay i).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q) : Direction W eval (Q - P) := by
  obtain ⟨m, _, _, p⟩ := depth_of_li psafe
  obtain ⟨n, _, _, q⟩ := depth_of_li qsafe
  refine ⟨⟨max m n, 1, zero_le_one, fun i hi => ?_⟩,
    (variation_of_li qsafe).sub (variation_of_li psafe)⟩
  exact within_sub_iff.mpr
    ((p i ((le_max_left ..).trans hi)).within_one (q i ((le_max_right ..).trans hi)) (live i))

/-- Every sufficiently small tilt of either sign preserves safety.
The original depth bound increases by at most one. -/
theorem Direction.tilt_ball (dir : Direction W eval H)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    ∃ δ : R, 0 < δ ∧ ∀ c : R, |c| ≤ δ →
      IsLogicalInductorStream W eval Set.univ (P + c • H) := by
  obtain ⟨localCap, ⟨m, K, hk, deep⟩, var⟩ := unrestricted_iff.mp safe
  obtain ⟨n, D, hd, bound⟩ := dir.1
  let e := 1 / (K + 1) - 1 / (K + 1 + 1)
  have nn := zero_le_one.trans hk
  have pos : 0 < e := sub_pos.mpr
    (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  refine ⟨e / (D + 1), by positivity, fun c le => ?_⟩
  have room : |c| * D ≤ e :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg c)).trans
      ((le_div_iff₀ (by positivity : 0 < D + 1)).mp le)
  refine unrestricted_iff.mpr ⟨localCap, ⟨max m n, K + 1, by linarith, fun i hi => ?_⟩,
    var.add_smul dir.2 c⟩
  exact (deep i ((le_max_left ..).trans hi)).transfer nn
    ((bound i ((le_max_right ..).trans hi)).tilt (P i) c)
    (by positivity) (le_sub_iff_add_le.mp room)

theorem Direction.tilt (dir : Direction W eval H)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    ∃ c : R, 0 < c ∧ IsLogicalInductorStream W eval Set.univ (P + c • H) := by
  obtain ⟨c, pos, tilt⟩ := dir.tilt_ball safe
  exact ⟨c, pos, tilt c (abs_of_pos pos).le⟩

/-- Exactly the admissible directions admit even a single nonzero tilt. -/
theorem direction_iff_tilt (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Direction W eval H ↔
      ∃ c : R, c ≠ 0 ∧ IsLogicalInductorStream W eval Set.univ (P + c • H) := by
  constructor
  · intro dir
    obtain ⟨c, pos, tilted⟩ := dir.tilt safe
    exact ⟨c, pos.ne', tilted⟩
  · rintro ⟨c, nz, tilted⟩
    have h := direction_of_safe live safe tilted
    rw [add_sub_cancel_left] at h
    simpa only [inv_smul_smul₀ nz] using h.smul c⁻¹

/-- Once a safe market exists, uniform relative consensus is equivalent
to vanishing of every direction. The right side is independent of prices. -/
theorem consensus_iff_directions (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    (∀ Q, IsLogicalInductorStream W eval Set.univ Q → Approaches W eval P Q) ↔
    (∀ H, Direction W eval H → Approaches W eval 0 H) := by
  constructor
  · intro agree H dir
    obtain ⟨c, pos, tilted⟩ := dir.tilt safe
    exact (approaches_tilt_iff pos.ne').mp (agree _ tilted)
  · intro vanish Q qsafe
    exact approaches_sub_iff.mp (vanish _ (direction_of_safe live safe qsafe))

/-- Resolution forces the directions to vanish even if a safe market
has yet to be constructed. Variation bounds the cost of waiting for
each fixed portfolio to resolve. -/
theorem Resolves.vanishes (resolve : Resolves W eval) (dir : Direction W eval H) :
    Approaches W eval 0 H := by
  obtain ⟨m, D, hd, bound⟩ := dir.1
  intro ε pos
  by_cases live : ∀ i, (W.atDay i).Nonempty
  · obtain ⟨n, hm, var⟩ := dir.2.small m (half_pos pos)
    refine ⟨n, fun i hi q d nn width => ?_⟩
    rcases nn.eq_or_lt with rfl | pd
    · simpa using bound i (hm.trans hi) q 0 le_rfl width
    let δ := ε / 2 / (D + 1)
    have tiny : 0 < δ := by unfold δ; positivity
    have small : D * δ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) tiny.le).trans_eq
        (mul_div_cancel₀ _ (by positivity : D + 1 ≠ 0))
    obtain ⟨j, later, narrow⟩ := resolve i _ (width.normalize pd) δ tiny
    have near := (bound j (hm.trans (hi.trans later)) _ _ tiny.le narrow).trans small
    rw [value_zero_left, zero_sub, abs_neg, value_smul, abs_mul, abs_of_pos (inv_pos.mpr pd),
      inv_mul_eq_div, div_le_iff₀ pd] at near
    have cost := (var.later hi).distance later (live j) pd width
    rw [Pi.zero_apply, value_zero_left, zero_sub, abs_neg, abs_le]
    rw [abs_le] at near cost
    constructor <;> linarith [near.1, near.2, cost.1, cost.2]
  obtain ⟨j, empty⟩ := not_forall.mp live
  refine ⟨max m j, fun i hi q d nn _ => ?_⟩
  have flat : Spread (W.atDay i) eval q 0 :=
    fun w hw => False.elim (empty ⟨w, W.anti ((le_max_right ..).trans hi) hw⟩)
  have h := bound i ((le_max_left ..).trans hi) q 0 le_rfl flat
  rw [mul_zero] at h
  exact h.trans (mul_nonneg pos.le nn)

end Rati.LogicalInduction.Universal
