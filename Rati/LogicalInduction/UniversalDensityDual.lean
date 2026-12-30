/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDensity
import Rati.LogicalInduction.UniversalConsensus

/-!
# Separating a portfolio from a dictionary

Quotient the eventual spread test by all linear combinations of the
books. A portfolio at positive distance supports a consistent comparison
valuing it positively, while all dictionary positions cost zero.
Approximating this comparison on the stream of differences of worlds
produces a direction in which safe prices can move undetected.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {ι : Type*} {books : ι → Portfolio Φ R} {Z : Market ι R}
  {u : Portfolio ι R}

namespace Dictionary

/-- A lower bound on the value of a change of prices. A residual
spread d permits values down to -d. Every dictionary position is free. -/
def moduloBooks (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) : QuoteCone Φ R :=
  {x | ∃ n u, Spread (W.atDay n) eval (x.1 - Finsupp.linearCombination R books u) (-x.2)}

theorem coherent_moduloBooks (live : ∀ n, (W.atDay n).Nonempty) :
    Coherent (moduloBooks W eval books) := by
  constructor
  · intro b
    constructor
    · rintro ⟨n, u, lim⟩
      obtain ⟨w, hw⟩ := live n
      simpa using lim w hw w hw
    exact fun nn => ⟨0, 0, fun _ _ _ _ => by simpa⟩
  · rintro q r a b ⟨i, u, left⟩ ⟨j, v, right⟩
    refine ⟨max i j, u + v, ?_⟩
    simp only [map_add, add_sub_add_comm, neg_add]
    exact (left.mono (W.anti (le_max_left ..))).add (right.mono (W.anti (le_max_right ..)))
  rintro q b ⟨i, u, width⟩ c hc
  refine ⟨i, c • u, ?_⟩
  simp only [map_smul, ← smul_sub, ← mul_neg]
  exact width.smul c hc

omit [IsStrictOrderedRing R] in
theorem free (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) (u : Portfolio ι R) :
    (Finsupp.linearCombination R books u, 0) ∈ moduloBooks W eval books :=
  ⟨0, u, fun _ _ _ _ => by simp⟩

/-- The missing inequality lets us choose the positive sign at the
distance of the witness. No normed-space separation theorem is needed. -/
theorem separate (live : ∀ n, (W.atDay n).Nonempty)
    (gap : ∀ n ≥ m, ∀ u, ¬ Spread (W.atDay n) eval
      (q - Finsupp.linearCombination R books u) ε) :
    ∃ C : QuoteCone Φ R, Coherent C ∧ Decides C ∧
      moduloBooks W eval books ⊆ C ∧ (q, ε) ∈ C := by
  have absent : (-q, -ε) ∉ moduloBooks W eval books := by
    rintro ⟨n, u, h⟩
    apply gap (max m n) (le_max_left ..) (-u)
    simp only [map_neg, sub_neg_eq_add]
    have width := h.neg.mono (W.anti (le_max_right m n))
    simpa only [neg_sub, sub_neg_eq_add, add_comm, neg_neg] using width
  obtain ⟨S, ok, sub, test⟩ := (coherent_moduloBooks live).extend absent
  obtain ⟨C, inc, h, tc⟩ := ok.decide
  exact ⟨C, h, tc, sub.trans inc, inc test⟩

/-- Pairing each world with every other world on the same date makes
the spread test available as an ordinary payoff bound. -/
def contrasts (W : WorldStream World) : WorldStream (World × World) where
  atDay n := W.atDay n ×ˢ W.atDay n
  anti _ _ le _ hw := ⟨W.anti le hw.1, W.anti le hw.2⟩

theorem contrasts_live (live : ∀ n, (W.atDay n).Nonempty) (i : ℕ) :
    ((contrasts W).atDay i).Nonempty := (live i).prod (live i)

theorem contrasts_valid (sub : moduloBooks W eval books ⊆ C) (i : ℕ) :
    Valid C ((contrasts W).atDay i) (Pairs.diff eval) := by
  intro q b low
  refine sub ⟨i, 0, fun w hw v hv => ?_⟩
  have h := low (v, w) ⟨hv, hw⟩
  simp only [Pairs.diff, value_sub_left] at h
  simp only [map_zero, sub_zero]
  linarith

theorem contrast_width (width : Spread (W.atDay i) eval q d) :
    Spread ((contrasts W).atDay i) (Pairs.diff eval) q (2*d) := by
  intro x hx y hy
  rw [Pairs.diff, Pairs.diff, value_sub_left, value_sub_left]
  linarith [width x.1 hx.1 x.2 hx.2, width y.2 hy.2 y.1 hy.1]

/-- Approximations move little on the books. Off the books, they still
cost at most a fixed number of spreads. -/
theorem conditional_bounds (sub : moduloBooks W eval books ⊆ C)
    (track : Tracks C ((contrasts W).atDay i) (Pairs.diff eval) ε p) :
    Within (W.atDay i) eval 0 p (1 + 2*ε) ∧
    Within (W.atDay i) (payoff eval books) 0 (fun j => value p (books j)) (2*ε) := by
  constructor
  · intro q d nn width
    have paid (v : Portfolio Φ R) (small : Spread (W.atDay i) eval v d) :
        -d ≤ value p v + ε * (2*d) :=
      track _ _ (sub ⟨i, 0, by simpa⟩) _ (by positivity) (contrast_width small)
    have upper := paid (-q) width.neg
    rw [value_neg] at upper
    rw [value_zero_left, zero_sub, abs_neg, abs_le]
    constructor <;> linarith [paid _ width]
  intro u d nn width
  have paid (v : Portfolio ι R) (small : Spread (W.atDay i) (payoff eval books) v d) :
      0 ≤ value (fun j => value p (books j)) v + ε * (2*d) := by
    rw [← value_combination]
    apply track _ _ (sub (free _ _ _ v)) _ (by positivity)
    apply contrast_width
    intro x hx y hy
    rw [value_combination, value_combination]
    exact small x hx y hy
  have upper := paid (-u) width.neg
  rw [value_neg] at upper
  rw [value_zero_left, zero_sub, abs_neg, abs_le]
  constructor <;> linarith [paid _ width]

variable [Archimedean R]

/-- A missing direction gives a perturbation invisible to the observer
but visible to traders of the full language. -/
theorem invisible (live : ∀ n, (W.atDay n).Nonempty)
    (approx : ∀ C : QuoteCone Φ R, Coherent C → Decides C → moduloBooks W eval books ⊆ C →
      ∀ i, ∀ a : R, 0 < a → ∃ p, Tracks C ((contrasts W).atDay i) (Pairs.diff eval) a p)
    (missing : ¬ Dense W eval books) :
    ∃ H, Direction W eval H ∧ Approaches W (payoff eval books) 0 (read H books) ∧
      ¬ Approaches W eval 0 H := by
  unfold Dense at missing
  push Not at missing
  obtain ⟨m, q, d, nn, width, ε, pos, gap⟩ := missing
  obtain ⟨C, ok, tc, sub, price⟩ := separate live gap
  let a (i : ℕ) := 1 * (1/2 : R)^(i+1)
  choose H track using fun i => approx C ok tc sub i (a i) (by unfold a; positivity)
  have var := tc.variation (m := 0) (W := contrasts W) (P := H) zero_le_one
    (fun i _ _ => track i)
  have small (e : R) (he : 0 < e) : ∃ n, ∀ i ≥ n, 2*a i ≤ e := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos he) (by norm_num : (1/2 : R) < 1)
    refine ⟨n, fun i hi => ?_⟩
    have le := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hi.trans (Nat.le_succ _))).trans hn.le
    change (1/2 : R)^(i+1) ≤ e/2 at le
    unfold a
    linarith
  refine ⟨H, ⟨?_, 0, 2*(2*1), ?_⟩, ?_, ?_⟩
  · obtain ⟨n, h⟩ := small 1 zero_lt_one
    refine ⟨n, 2, by norm_num, fun i hi v s hs test => ?_⟩
    exact ((conditional_bounds sub (track i)).1 v s hs test).trans
      (mul_le_mul_of_nonneg_right (by linarith [h i hi]) hs)
  · intro n hn _ T unit
    exact var.scaled hn (contrasts_live live n) T (by norm_num : (0:R) < 2) fun i hi =>
      by simpa using contrast_width (unit i hi)
  · intro e he
    obtain ⟨n, h⟩ := small e he
    refine ⟨n, fun i hi v s hs test => ?_⟩
    exact ((conditional_bounds sub (track i)).2 v s hs test).trans
      (mul_le_mul_of_nonneg_right (h i hi) hs)
  intro vanish
  let e := ε/(2*d+1)
  have he : 0 < e := by unfold e; positivity
  have eq : e*(2*d+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨i, small'⟩ := small e he
  obtain ⟨j, near⟩ := vanish e he
  let k := max m (max i j)
  have range : Spread (W.atDay k) eval q d := width.mono (W.anti (le_max_left ..))
  have lim := near k ((le_max_right ..).trans (le_max_right ..)) q d nn range
  rw [Pi.zero_apply, value_zero_left, zero_sub, abs_neg] at lim
  have pay := track k _ _ price _ (by positivity) (contrast_width range)
  have le := mul_le_mul_of_nonneg_right
    (small' k ((le_max_left ..).trans (le_max_right ..))) nn
  linarith [le_abs_self (value (H k) q)]

/-- Whenever the distinction is observable over the field, it can be
shown by perturbing *any* safe reference price path. -/
theorem challenge (safe : IsLogicalInductorStream W eval Set.univ P)
    (live : ∀ n, (W.atDay n).Nonempty)
    (approx : ∀ C : QuoteCone Φ R, Coherent C → Decides C → moduloBooks W eval books ⊆ C →
      ∀ i, ∀ a : R, 0 < a → ∃ p, Tracks C ((contrasts W).atDay i) (Pairs.diff eval) a p)
    (missing : ¬ Dense W eval books) :
    ∃ Q, IsLogicalInductorStream W eval Set.univ Q ∧
      Approaches W (payoff eval books) (read P books) (read Q books) ∧
      ¬ Approaches W eval P Q := by
  obtain ⟨H, dir, blind, visible⟩ := invisible live approx missing
  obtain ⟨c, pos, ok⟩ := dir.tilt safe
  refine ⟨_, ok, ?_, mt (approaches_tilt_iff pos.ne').mp visible⟩
  have eq : read (P + c • H) books = read P books + c • read H books := by
    funext i j
    simp only [read, Pi.add_apply, Pi.smul_apply, value_add_left, value_smul_left, smul_eq_mul]
  rw [eq]
  exact (approaches_tilt_iff pos.ne').mpr blind

/-- Complete characterization of dictionaries that determine every safe
forecast. A safe reference excludes the vacuous case. The observer only
needs to distinguish vanishing from persistent relative discrepancies. -/
theorem determines_iff (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ n, (W.atDay n).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Determines W eval books ↔ Dense W eval books := by
  refine ⟨fun tests => ?_, fun h => h.determines live⟩
  by_contra missing
  obtain ⟨Q, ok, near, far⟩ := challenge safe live (fun _ good tc sub i _ pos =>
    good.approximate tc access (contrasts_valid sub i) (contrasts_live live i) pos) missing
  exact far (tests P Q safe ok near)

end Dictionary
end Rati.LogicalInduction.Universal
