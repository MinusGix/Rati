/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFuture
import Rati.LogicalInduction.UniversalAgreement

/-!
# A persistent payoff gap supports a price difference

Keep the ordered pairs of surviving worlds whose payoffs on a chosen
portfolio differ by at least a fixed amount. The quotes approximating
all future floors of their differences have bounded total movement.
They assign a uniformly positive value to the chosen portfolio.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

namespace Pairs

/-- A fresh witnessing pair is permitted on every date. -/
def separated (W : WorldStream World) (eval : World → Φ → R)
    (q : Portfolio Φ R) (ε : R) : WorldStream (World × World) where
  atDay n := {w | w.1 ∈ W.atDay n ∧ w.2 ∈ W.atDay n ∧
    ε ≤ value (eval w.1) q - value (eval w.2) q}
  anti _ _ h _ hw := ⟨W.anti h hw.1, W.anti h hw.2.1, hw.2.2⟩

/-- Pairwise differences of payoff vectors. -/
def diff (eval : World → Φ → R) (w : World × World) := eval w.1 - eval w.2

omit [IsStrictOrderedRing R] in
theorem live (gap : ∀ j ≥ m, ¬ Spread (W.atDay j) eval q ε) (i : ℕ) :
    ((separated W eval q ε).atDay i).Nonempty := by
  have h := gap (max m i) (le_max_left ..)
  unfold Spread at h
  push Not at h
  obtain ⟨w, hw, v, hv, far⟩ := h
  exact ⟨(w,v), W.anti (le_max_right ..) hw, W.anti (le_max_right ..) hv, far.le⟩

theorem bounds {r : Portfolio Φ R} (h : Spread (W.atDay i) eval r d)
    (w : World × World) (hw : w ∈ (separated W eval q ε).atDay i) :
    |value (diff eval w) r| ≤ d := by
  rw [diff, value_sub_left, abs_le]
  exact ⟨by linarith [h w.2 hw.2.1 w.1 hw.1], h w.1 hw.1 w.2 hw.2.1⟩

theorem width {r : Portfolio Φ R} (h : Spread (W.atDay i) eval r d) :
    Spread ((separated W eval q ε).atDay i) (diff eval) r (2*d) := by
  intro w hw v hv
  linarith [(abs_le.mp (bounds h w hw)).2, (abs_le.mp (bounds h v hv)).1]

theorem variation (gap : ∀ j ≥ m, ¬ Spread (W.atDay j) eval q ε)
    (var : VariationAt (separated W eval q ε) (diff eval) P 0 V) :
    VariationAt W eval P 0 (2*V) := by
  intro n hn _ H test
  exact var.scaled hn (live gap n) H (by norm_num : (0:R) < 2)
    (fun i hi => by simpa using width (q := q) (ε := ε) (test i hi))

/-- An eventual gap of size `ε` has a positive witness throughout
the tail. The price difference has uniformly bounded relative size
and finite total movement in the original units. -/
theorem witness [Archimedean R] (access : Countable Φ ∨ HasSuprema R)
    (unit : Spread (W.atDay m) eval q 1) (pos : 0 < ε)
    (gap : ∀ j ≥ m, ¬ Spread (W.atDay j) eval q ε) :
    ∃ H, FiniteVariation W eval H ∧
      (∀ i (r : Portfolio Φ R) d, 0 ≤ d → Spread (W.atDay i) eval r d →
        |value (H i) r| ≤ 3*d) ∧
      ∀ i ≥ m, ε/2 ≤ value (H i) q := by
  let η := min 1 (ε/4)
  have nn : 0 < η := by unfold η; positivity
  obtain ⟨H, var, lower⟩ := future_quotes access (live gap) (diff eval) nn
  refine ⟨H, ⟨0, _, variation gap var⟩, ?_, fun i hi => ?_⟩
  · intro i r d hd spread
    have upper (z : Portfolio Φ R) (test : Spread (W.atDay i) eval z d) :
        -d ≤ value (H i) z + η * (2*d) :=
      lower i i z _ _ (fun w hw => (abs_le.mp (bounds test w hw)).1)
        (by positivity) (width test)
    have hi := upper _ spread.neg
    rw [value_neg] at hi
    have lim := mul_le_mul_of_nonneg_right (show η ≤ 1 from min_le_left ..) hd
    rw [abs_le]
    constructor <;> linarith [upper _ spread]
  have test := width (q := q) (ε := ε) (unit.mono (W.anti hi))
  have lo := lower i i q ε _ (fun w hw => by
    rw [diff, value_sub_left]
    exact hw.2.2) (by norm_num) test
  linarith [show η ≤ ε/4 from min_le_right ..]

end Pairs
end Rati.LogicalInduction.Universal
