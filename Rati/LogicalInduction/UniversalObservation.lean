/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalTwoDates

/-!
# Checking safety with no reference market and no future prices

On resolving evidence, persistence makes any feasible price sequence
pass every fixed test with any gross constant strictly greater than
one, eventually for that test. Adding the local ceiling condition and
a finite budget for overnight changes then suffices for safety.
This implication works for arbitrary languages over the rationals.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {D A : R}

/-- A feasible price inherits all common bounds on the later payoffs.
This includes the approximate lower bound for an earlier ticket. -/
theorem PersistsAt.lower (keep : PersistsAt W eval m D) (pos : 0 < D)
    (t : Ticket W eval m) (hn : t.day ≤ n) (small : Spread (W.atDay n) eval t.shares ε)
    (ok : Respects (W.atDay n) eval p) :
    t.demand D - ε ≤ value p t.shares :=
  ok _ _ (fun _ hw => sub_le_iff_le_add.mpr (keep.near pos t hn small _ hw))
    (keep.live pos t.late ⟨_, t.possible⟩ hn)

/-- A fixed floor that is strictly exceeded once, late enough, stays
strictly below eventual prices. The separation may depend on the bet. -/
theorem PersistsAt.margin (keep : PersistsAt W eval m D) (pos : 0 < D)
    (settle : Resolves W eval) (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (ok : Feasible W eval P) (t : Ticket W eval m)
    (gain : t.floor < value (eval t.winner) t.shares) :
    ∃ δ : R, 0 < δ ∧ ∃ j ≥ t.day, ∀ n ≥ j, δ ≤ value (P n) t.shares - t.floor := by
  let δ := ((value (eval t.winner) t.shares - t.floor) / D) / 2
  have hd : 0 < δ := half_pos (div_pos (sub_pos.mpr gain) pos)
  obtain ⟨a, late⟩ := ok
  obtain ⟨b, hb, small⟩ := settle.above (cap _) t.valid hd
  refine ⟨δ, hd, max a b, hb.trans (le_max_right ..), fun n hn => ?_⟩
  have bn := (le_max_right ..).trans hn
  have paid := keep.lower pos t (hb.trans bn) (small.mono (W.anti bn))
    (late _ ((le_max_left ..).trans hn))
  unfold Ticket.demand at paid
  unfold δ at *
  linarith

/-- Any fixed bet passes with an arbitrarily small relative slack
over its floor. The dates need not be uniform over bets or floors. -/
theorem Resolves.fixed (settle : Resolves W eval)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (keep : Persists W eval) (ok : Feasible W eval P) (one : 1 < A)
    (q : Portfolio Φ R) (b : R) :
    ∃ j, ∀ n ≥ j, (∀ w ∈ W.atDay n, b ≤ value (eval w) q) →
      ∀ w ∈ W.atDay n, value (eval w) q - b ≤ A * (value (P n) q - b) := by
  obtain ⟨m, D, hd, persist⟩ := keep
  by_cases pass : ∃ i ≥ m, ∀ w ∈ W.atDay i, b ≤ value (eval w) q
  · obtain ⟨i, hi, low⟩ := pass
    by_cases wins : ∃ w ∈ W.atDay i, b < value (eval w) q
    · obtain ⟨w, hw, gain⟩ := wins
      obtain ⟨δ, pos, j, _, margin⟩ := persist.margin (zero_lt_one.trans_le hd)
        settle cap ok ⟨i, hi, q, b, low, w, hw⟩ gain
      change ∀ n ≥ j, δ ≤ value (P n) q - b at margin
      obtain ⟨a, late⟩ := ok
      obtain ⟨k, _, small⟩ := settle.above (cap i) low (mul_pos (sub_pos.mpr one) pos)
      refine ⟨max (max a k) j, fun n hn _ v hv => ?_⟩
      have an : a ≤ n := by omega
      have kn : k ≤ n := by omega
      have lim := late n an q (value (eval v) q - (A-1)*δ)
        (fun u hu => sub_le_comm.mp (small.mono (W.anti kn) v hv u hu)) ⟨_, hv⟩
      linarith [mul_le_mul_of_nonneg_left (margin n (by omega)) (sub_nonneg.mpr one.le)]
    push Not at wins
    obtain ⟨a, late⟩ := ok
    refine ⟨max a i, fun n hn low' w hw => ?_⟩
    exact (sub_nonpos.mpr (wins w (W.anti ((le_max_right ..).trans hn) hw))).trans
      (mul_nonneg (zero_le_one.trans one.le)
        (sub_nonneg.mpr (late _ ((le_max_left ..).trans hn) _ _ low' ⟨_, hw⟩)))
  exact ⟨m, fun i hi h => (pass ⟨i, hi, h⟩).elim⟩

/-- No access hypothesis or safe reference price appears in this criterion. -/
theorem Resolves.safe_iff [Archimedean R] (settle : Resolves W eval) :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Persists W eval ∧
        Feasible W eval P ∧ FiniteVariation W eval P := by
  constructor
  · intro safe
    exact ⟨(unrestricted_iff.mp safe).1, persists_of_safe safe,
      (daily_of_safe safe).feasible, variation_of_li safe⟩
  rintro ⟨cap, keep, ok, var⟩
  refine fixed_tests_iff.mpr ⟨cap, keep, ⟨2, by norm_num, fun q b i => ?_⟩, var⟩
  obtain ⟨n, test⟩ := settle.fixed cap keep ok (by norm_num : (1 : R) < 2) q b
  exact ⟨max n i, le_max_right .., test _ (le_max_left ..)⟩

end Rati.LogicalInduction.Universal
