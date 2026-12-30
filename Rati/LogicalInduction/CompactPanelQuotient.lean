/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelPivot

/-!
# Comparing prices of a varying normalized order

Only the prices of fixed finite-spread directions need to be
bounded on the chosen trials. Remove one such direction at a
time. The residual loses a coordinate and keeps its coefficient
bounds. No bound on an individual share price is needed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

open Filter

variable {u : Ultrafilter (Φ → ℚ)} {F : Finset Φ}
  {H : (Φ → ℚ) → Portfolio Φ ℚ} {y z : (Φ → ℚ) → ℚ}

noncomputable def trim (q h : Portfolio Φ ℚ) (j : Φ) :=
  q + (-(q j * (h j)⁻¹)) • h

theorem trim_support {h : Portfolio Φ ℚ} {j : Φ} [DecidableEq Φ]
    (left : q.support ⊆ F) (right : h.support ⊆ F) (pivot : h j ≠ 0) :
    (trim q h j).support ⊆ F.erase j := by
  intro k hk
  refine mem_erase.mpr ⟨?_, (Finsupp.support_add.trans
    (union_subset left (Finsupp.support_smul.trans right))) hk⟩
  rintro rfl
  apply Finsupp.mem_support_iff.mp hk
  simp [trim, pivot]

theorem trim_value (p : Φ → ℚ) (h : Portfolio Φ ℚ) (k : Φ) (q : Portfolio Φ ℚ) :
    value p (trim q h k) = value p q - (q k * (h k)⁻¹) * value p h := by
  rw [trim, value_add, value_smul, neg_mul, sub_eq_add_neg]

theorem coalesces (small : ∀ p, (H p).support ⊆ F)
    (coeff : ∀ j, LocalBound u (fun p => H p j))
    (price : ∀ p, LocalBound u (fun z => value z (H p))) (pos : 0 < ε) :
    ∀ᶠ p in u, ∀ᶠ z in u, |value p (H p) - value z (H p)| ≤ ε := by
  classical
  induction F using Finset.strongInductionOn generalizing H ε with
  | _ F ih =>
    by_cases empty : ∀ p, H p = 0
    · simp [empty, pos.le]
    obtain ⟨a, ne⟩ := not_forall.mp empty
    obtain ⟨j, hit⟩ := Finsupp.support_nonempty_iff.mpr ne
    have pivot := Finsupp.mem_support_iff.mp hit
    let G (p) := trim (H p) (H a) j
    have sub (p) : (G p).support ⊆ F.erase j :=
      trim_support (small p) (small a) pivot
    have scalar := (coeff j).mul (LocalBound.const ((H a) j)⁻¹)
    have next (k) : LocalBound u (fun p => G p k) := by
      have ok := (coeff k).sub (scalar.mul (LocalBound.const ((H a) k)))
      simpa only [G, trim, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, neg_mul,
        sub_eq_add_neg] using ok
    have tag (p) : LocalBound u (fun z => value z (G p)) := by
      simp only [G, trim_value]
      exact (price p).sub ((LocalBound.const _).mul (price a))
    have rest := ih _ (erase_ssubset (small a hit)) sub next tag (half_pos pos)
    obtain ⟨b, bp, bound⟩ := scalar
    have close := (price a).close (div_pos (half_pos pos) bp)
    refine ((rest.and bound).and close).mono fun p hp => (hp.1.1.and hp.2).mono fun z hz => ?_
    have part := mul_le_mul hp.1.2 hz.2 (abs_nonneg _) bp.le
    rw [mul_div_cancel₀ _ bp.ne', ← abs_mul] at part
    have step := add_le_add hz.1 part
    rw [add_halves] at step
    refine le_trans ?_ step
    apply le_trans _ (abs_add_le ..)
    simp only [G, trim_value]
    exact le_of_eq (congrArg abs (by ring))

theorem Trials.valued (h : Trials u s eval r a) (wide : Spread s eval q 1) :
    LocalBound u (fun z => value z q) := by
  refine ⟨|a| + |value r q| + 1, by positivity, (h.price one_pos wide).mono fun z hz => ?_⟩
  rw [mul_one] at hz
  exact (abs_sub_abs_le_abs_sub _ _ |>.trans hz |>.trans (le_abs_self _)
    |> sub_le_iff_le_add.mp).trans (le_add_of_nonneg_right zero_le_one)

/-- Test the realized unit order itself at a second trial.
The set of normalized portfolios may have no rational limit. -/
theorem Trials.unit (h : Trials u s eval r a) (small : ∀ p, (H p).support ⊆ F)
    (free : ∀ q : Portfolio Φ ℚ, q.support ⊆ F → Spread s eval q 0 → q = 0)
    (unit : ∀ p, Spread s eval (H p) 1) (pos : 0 < ε) :
    ∀ᶠ p in u, |value p (H p) - value r (H p)| ≤ a + ε := by
  have coeff := spread_controls (u := u) small free unit
  refine (coalesces small coeff (fun p => h.valued (unit p)) pos).mono fun p close => ?_
  obtain ⟨z, first, second⟩ := (close.and (h.price one_pos (unit p))).exists
  rw [mul_one] at second
  exact (abs_sub_le _ (value z (H p)) _).trans ((add_le_add first second).trans_eq (add_comm ..))

/-- Normalize after observing the submitted order. The spread
bound can depend on the submitted prices. -/
theorem Trials.free (h : Trials u s eval r a) (small : ∀ p, (H p).support ⊆ F)
    (free : ∀ q : Portfolio Φ ℚ, q.support ⊆ F → Spread s eval q 0 → q = 0)
    (pos : 0 < ε) :
    ∀ᶠ p in u, Slippage s eval p r (a + ε) (H p) := by
  classical
  have one (p) : ∃ v : Portfolio Φ ℚ, v.support ⊆ F ∧ Spread s eval v 1 ∧
      (|value p v - value r v| ≤ a + ε → Slippage s eval p r (a + ε) (H p)) := by
    by_cases ok : Slippage s eval p r (a + ε) (H p)
    · exact ⟨0, by simp, by simp [Spread], fun _ => ok⟩
    unfold Slippage at ok
    push Not at ok
    obtain ⟨d, dp, wide, high⟩ := ok
    have positive : 0 < d+1 := by positivity
    have cap : Spread s eval (H p) (d+1) :=
      fun x hx y hy => (wide x hx y hy).trans (le_add_of_nonneg_right zero_le_one)
    refine ⟨(d+1)⁻¹ • H p, Finsupp.support_smul.trans (small p), cap.normalize positive,
      fun le => (high.not_ge ?_).elim⟩
    rwa [value_smul, value_smul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr positive),
      inv_mul_eq_div, div_le_iff₀ positive] at le
  choose G inside narrow test using one
  exact (h.unit inside free narrow pos).mono test

end Panel

end Rati.LogicalInduction.Compact
