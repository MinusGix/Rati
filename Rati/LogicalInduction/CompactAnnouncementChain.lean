/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCoverageConvex
import Rati.LogicalInduction.CompactAnnouncementUniform

/-!
# Certificates without branching

A finite chain of solvent portfolios can be chosen in advance.
Each transition costs at most the value of its predecessor at
every price on that date. If menus can clear orders against their
own rows, a winning adaptive strategy yields such a chain with
arbitrarily little extra initial cash. Menus may move freely.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Chain

open Game (capital)
open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {E : ℕ → Set (Φ → ℚ)} {A B : Set (Φ → ℚ)}
  {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ} {f : Family Φ}

inductive Path (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) : ℕ → Gamble Φ ℚ → Prop where
  | last {i : ℕ} {a b : Gamble Φ ℚ} (sol : Solvent W eval i b)
      (cheap : ∀ p ∈ D i, value b p ≤ value a p)
      (hit : High W eval i b) : Path W eval D i a
  | next {i : ℕ} {a b : Gamble Φ ℚ} (sol : Solvent W eval i b)
      (cheap : ∀ p ∈ D i, value b p ≤ value a p)
      (later : Path W eval D (i+1) b) : Path W eval D i a

theorem Path.restrict (h : Path W eval D n a) (sub : ∀ i ≥ n, E i ⊆ D i) :
    Path W eval E n a := by
  induction h with
  | last sol cheap hit => exact .last sol (fun p hp => cheap p (sub _ le_rfl hp)) hit
  | next sol cheap _ ih =>
    exact .next sol (fun p hp => cheap p (sub _ le_rfl hp))
      (ih fun i le => sub i ((Nat.le_succ _).trans le))

/-- One comparison menu may be picked per date, after seeing the announced
bid. Their concatenation is independent of the prices on the resulting path. -/
theorem reduce {permit : ℕ → Set (Φ → ℚ) → Prop}
    (default : ∀ i, permit i (D i))
    (choose : ∀ i ≥ n, ∀ L, Bid Φ L → ∀ ε : ℚ, 0 < ε →
      ∃ B, permit i B ∧ ∃ p ∈ D i, ∀ r ∈ B, gain L p r ≤ ε)
    (win : Wins W eval D n a) (pos : 0 < ε) :
    ∃ E, (∀ i, permit i (E i)) ∧ Path W eval E n (a + (ε, 0)) := by
  apply win (fun i b => n ≤ i → ∀ e : ℚ, 0 < e →
    ∃ E, (∀ j, permit j (E j)) ∧ Path W eval E i (b + (e, 0))) _ le_rfl ε pos
  rintro i g ⟨L, run, low, success⟩ le e ep
  obtain ⟨B, ok, p, hp, cheap⟩ := choose i le L run _ (half_pos ep)
  let b := next g p (L p) + (e/2, 0)
  have mark r : value b r = value (next g p (L p)) r + e/2 := by
    unfold b
    rw [value_add, value_cash]
  have sol : Solvent W eval i b := fun w hw => by
    rw [mark]
    exact add_nonneg (low p w hw) (half_pos ep).le
  have bound r (fit : r ∈ B) : value b r ≤ value (g + (e, 0)) r := by
    rw [mark, mark_next, value_add, value_cash]
    have h : Universal.value r (L p) - Universal.value p (L p) ≤ e/2 := cheap r fit
    linarith only [h]
  have join E (approved : ∀ j, permit j (E j)) : ∀ j, permit j (Function.update E i B j) := by
    intro j
    by_cases eq : j = i
    · subst j
      simpa using ok
    rw [Function.update_of_ne eq]
    exact approved j
  rcases success p hp with ⟨w, hw, high⟩ | later
  · exact ⟨_, join D default, .last sol (by simpa using bound) ⟨w, hw, by
      rw [mark]
      exact high.trans (lt_add_of_pos_right _ (half_pos ep))⟩⟩
  obtain ⟨E, allowed, path⟩ := later (le.trans (Nat.le_succ _)) _ (half_pos ep)
  refine ⟨_, join E allowed, .next sol (by simpa using bound) (path.restrict ?_)⟩
  intro j late
  rw [Function.update_of_ne (show j ≠ i by omega)]

theorem extract (clear : ∀ i ≥ n, Clears (D i) id (D i))
    (win : Wins W eval D n a) (pos : 0 < ε) : Path W eval D n (a + (ε, 0)) := by
  obtain ⟨E, eq, path⟩ := reduce (permit := fun i B => B = D i) (fun _ => rfl)
    (fun i le L run e ep => ⟨_, rfl, clear i le L run e ep⟩) win pos
  rwa [funext eq] at path

theorem cash_path (clear : ∀ i ≥ n, Clears (D i) id (D i))
    (win : Wins W eval D n (c, 0)) (lt : c < d) : Path W eval D n (d, 0) := by
  simpa only [Prod.mk_add_mk, add_zero, show c+(d-c) = d by ring] using
    extract clear win (sub_pos.mpr lt)

def Fixed (B : Set (Φ → ℚ)) (L : Request Φ) :=
  ∀ p ∈ B, ∀ r ∈ B, L p = L r

/-- A transition justified by the smaller menu B is made usable
on A by supplying a bid and an upper bound on any underpayment.
On actual rows there is no underpayment. -/
def Move (s : Set World) (eval : World → Φ → ℚ) (A B : Set (Φ → ℚ))
    (a b : Gamble Φ ℚ) :=
  ∃ L x, Bid Φ L ∧ Scalar Φ x ∧ Fixed B L ∧
    (∀ p ∈ A, x p ≤ 0) ∧ ∀ p, ∀ w ∈ s,
      value b (eval w) ≤ value (next a p (L p)) (eval w) + x p

def Implements (W : WorldStream World) (eval : World → Φ → ℚ)
    (D E : ℕ → Set (Φ → ℚ)) (n : ℕ) :=
  ∀ i ≥ n, ∀ a b, (∀ p ∈ E i, value b p ≤ value a p) →
    Move (W.atDay i) eval (D i) (E i) a b

theorem exchange (a b : Gamble Φ ℚ) (p r : Φ → ℚ) :
    value (next a p (b.2 + -a.2)) r = value b r - (value b p - value a p) := by
  have eq (g : Gamble Φ ℚ) (u) : value g u = g.1 + Universal.value u g.2 := rfl
  rw [mark_next]
  simp only [Universal.value_add, Universal.value_neg, eq]
  ring

theorem expense (a b : Gamble Φ ℚ) : Scalar Φ (fun p => value b p - value a p) :=
  ((Scalar.const b.1).add (.cost b.2)).sub ((Scalar.const a.1).add (.cost a.2))

theorem direct (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) (n) :
    Implements W eval D D n := by
  intro i _ a b cheap
  refine ⟨_, _, .fixed (b.2 + -a.2), expense a b, fun _ _ _ _ => rfl,
    fun p fit => sub_nonpos.mpr (cheap p fit), fun p w _ => ?_⟩
  rw [exchange, sub_add_cancel]

theorem taper (run : Scalar Φ x) (pos : 0 < ε) :
    ∃ y, Scalar Φ y ∧ (∀ p, x p ≤ 0 → y p = 1) ∧
      ∀ p, 0 ≤ y p ∧ y p ≤ 1 ∧ y p * x p ≤ ε := by
  let f p := max 0 (x p) * ε⁻¹
  let y p := max 0 (1 - f p)
  have rule : Scalar Φ y :=
    (Scalar.const 0).max ((Scalar.const 1).sub (((Scalar.const 0).max run).mul (.const _)))
  refine ⟨y, rule, fun p neg => ?_, fun p => ?_⟩
  · simp [y, f, max_eq_left neg]
  have nn : 0 ≤ f p := mul_nonneg (le_max_left ..) (inv_pos.mpr pos).le
  have yp : 0 ≤ y p := le_max_left ..
  have le : y p ≤ 1 := max_le zero_le_one (sub_le_self _ nn)
  refine ⟨yp, le, ?_⟩
  rcases le_or_gt (x p) ε with small | big
  · exact (mul_le_mul_of_nonneg_left small yp).trans (mul_le_of_le_one_left pos.le le)
  have ge : 1 ≤ f p := by
    unfold f
    rw [← div_eq_mul_inv, one_le_div pos]
    exact big.le.trans (le_max_right ..)
  rw [show y p = 0 from max_eq_left (sub_nonpos.mpr ge), zero_mul]
  exact pos.le

end Chain

end Announcement

end Rati.LogicalInduction.Compact
