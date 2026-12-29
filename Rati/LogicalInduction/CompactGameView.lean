/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCriterion
import Rati.LogicalInduction.CompactPanelOrders

/-!
# How price observations restrict the growth of orders

A view declares which approaches to a quoted row count as
indistinguishable in the limit. The trader may still make a
discontinuous choice. It must be unable to turn vanishing price
errors along these approaches into a nonvanishing cash discrepancy
on the very order it submits.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

open Filter

/-- Every tested approach preserves strict affine inequalities.
Extra observations can restrict the approaches to be tested. -/
structure View (Φ : Type*) where
  finite : Prop
  extra : (Φ → ℚ) → Ultrafilter (Φ → ℚ) → Prop

def View.full : View Φ := ⟨False, fun _ _ => False⟩
def View.exact : View Φ := ⟨True, fun _ _ => False⟩

variable {mode : View Φ} {v : Ultrafilter (Φ → ℚ)} {ε : ℚ}

/-- Strict price comparisons are open tests. -/
def Approaches (v : Ultrafilter (Φ → ℚ)) (p : Φ → ℚ) :=
  ∀ a b : Gamble Φ ℚ, value a p < value b p → ∀ᶠ r in v, value a r < value b r

def View.Limit (mode : View Φ) (p : Φ → ℚ) (v : Ultrafilter (Φ → ℚ)) :=
  mode.extra p v ∧ Approaches v p

def CloseCost (p : Φ → ℚ) (v : Ultrafilter (Φ → ℚ))
    (L : (Φ → ℚ) → Portfolio Φ ℚ) :=
  ∀ ε : ℚ, 0 < ε → ∀ᶠ r in v, |Universal.value p (L r) - Universal.value r (L r)| ≤ ε

def Controlled (mode : View Φ) (z : Market Φ ℚ → Trader Φ ℚ) :=
  ∀ n (H : Market Φ ℚ) p v, mode.Limit p v →
    CloseCost p v (fun r => z (Function.update H n r) n)

def Chooses {I : Type*} (mode : View Φ) (pick : (Φ → ℚ) → I) :=
  (mode.finite → Reads pick) ∧ ∀ p v, mode.Limit p v → ∃ i, ∀ᶠ r in v, pick r = i

variable {L M : (Φ → ℚ) → Portfolio Φ ℚ}

theorem CloseCost.zero : CloseCost p v (fun _ => 0) :=
  fun _ he => Eventually.of_forall (by simp [he.le])

theorem CloseCost.add (left : CloseCost p v L) (right : CloseCost p v M) :
    CloseCost p v (fun r => L r + M r) := by
  intro d pos
  refine ((left _ (half_pos pos)).and (right _ (half_pos pos))).mono fun r le => ?_
  rw [Universal.value_add, Universal.value_add, add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add le.1 le.2).trans_eq (add_halves _))

theorem CloseCost.mul (ok : CloseCost p v L) (d : ℚ) : CloseCost p v (fun r => d • L r) := by
  intro e pos
  have hp : 0 < |d| + 1 := by positivity
  refine (ok _ (div_pos pos hp)).mono fun r le => ?_
  rw [Universal.value_smul, Universal.value_smul, ← mul_sub, abs_mul]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) le (abs_nonneg _) hp.le).trans_eq
    (mul_div_cancel₀ _ hp.ne')

theorem CloseCost.select {I : Type*} {pick : (Φ → ℚ) → I}
    {plan : I → (Φ → ℚ) → Portfolio Φ ℚ}
    (fixed : ∃ i, ∀ᶠ r in v, pick r = i) (ok : ∀ i, CloseCost p v (plan i)) :
    CloseCost p v (fun r => plan (pick r) r) := by
  obtain ⟨i, same⟩ := fixed
  intro d pos
  exact (same.and (ok i d pos)).mono fun r h => by dsimp only; rw [h.1]; exact h.2

theorem Approaches.affine (lim : Approaches v p) (q : Portfolio Φ ℚ) (pos : 0 < ε) :
    ∀ᶠ r in v, |Universal.value p q - Universal.value r q| ≤ ε := by
  let x := Universal.value p q
  have low := lim (x - ε, 0) (0, q) (by
    rw [value_cash]
    change x - ε < 0 + x
    linarith only [pos])
  have high := lim (0, q) (x + ε, 0) (by
    rw [value_cash]
    change 0 + x < x + ε
    linarith only [pos])
  refine (low.and high).mono fun r h => ?_
  rw [value_cash, value_cash] at h
  change x - ε < 0 + Universal.value r q ∧ 0 + Universal.value r q < x + ε at h
  change |x - Universal.value r q| ≤ ε
  exact abs_le.mpr ⟨by linarith only [h.2], by linarith only [h.1]⟩

/-- Continuous expression orders are controlled for every view.
It suffices to apply the portfolio bound on a single dummy world
where every portfolio has zero spread. -/
theorem Approaches.order (lim : Approaches v p) (H : Market Φ ℚ) (n : ℕ)
    (d : DayStrategy Φ ℚ) :
    CloseCost p v (fun r => d.toPortfolio (Function.update H n r)) := by
  intro ε pos
  let e : Unit → Φ → ℚ := fun _ => p
  have trials : Panel.Trials v Set.univ e p (ε / 4) :=
    fun q _ => (lim.affine q (by positivity : 0 < ε / 4)).mono fun _ le =>
      (le_abs_self _).trans le
  have box (j) := trials.bounded_at (j := j) ⟨|p j|, fun _ _ => le_rfl⟩
  obtain ⟨F, supp, coeff⟩ := Panel.Scaled.book H n d
  refine (Panel.Scaled.controls trials (Panel.Scaled.exact_of_box trials box) supp coeff
    (by positivity : 0 < ε / 4)).mono fun r step => ?_
  have h := step 1 one_pos (fun _ _ _ _ => by simp [e])
  rw [abs_sub_comm]
  exact h.trans_eq (by ring)

end Game

end Rati.LogicalInduction.Compact
