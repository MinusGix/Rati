/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Exposure

/-!
# A menu criterion with no boundedness assumptions

With infinitely many listings on a single day, there may be no bound on
the exposure of that day's orders, even though each fixed order is safe.
A separate bound for each sequence of selections gives an exact test.
-/

namespace Rati.LogicalInduction.Exposure.Menu

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {M : Menu Φ R} {W : WorldStream World} {v : World → Φ → R}
    {K : Rules Φ R} {A P Q : Market Φ R} {s t N : ℕ} {δ C : R} {T : Trader Φ R}
    {p : ℕ → Option Φ} {g : World → ℕ → Φ → R}

/-- The bound may depend on the selected claims. It must hold for all
horizons and all worlds plausible at the horizon. -/
def PerSelection (M : Menu Φ R) (W : WorldStream World) (g : World → ℕ → Φ → R) : Prop :=
  ∀ p, M.Selects p → ∃ B : R, ∀ N, ∀ w ∈ W.atDay N, M.charge p (g w) N ≤ B

theorem PerSelection.one (h : M.PerSelection W g) (n : ℕ) (x : Φ) (hx : x ∈ M.listed n) :
    ∃ B : R, 0 ≤ B ∧ ∀ w ∈ W.atDay n, M.volume n * |g w n x| ≤ B := by
  let p (i : ℕ) := if i = n then some x else none
  have sel : M.Selects p := by
    intro i y eq
    by_cases hi : i = n
    · subst i
      obtain rfl : x = y := by simpa [p] using eq
      exact hx
    · simp [p, hi] at eq
  obtain ⟨B, hb⟩ := h p sel
  refine ⟨max B 0, le_max_right _ _, fun w hw => le_trans ?_
    ((hb n w hw).trans (le_max_left _ _))⟩
  simpa only [charge, p, fee, ↓reduceIte] using Finset.single_le_sum
    (f := fun i => M.fee (g w i) i (p i))
    (fun _ _ => fee_nonneg ..) (Finset.mem_range.mpr (Nat.lt_succ_self n))

private def narrow (M : Menu Φ R) (F : ℕ → Finset Φ) : Menu Φ R :=
  { M with listed := fun n => ↑(F n) }

/-- For a fixed schedule the supports form finite menus. On these a bound
for each listed claim absorbs the whole initial segment. -/
private theorem narrow_limited (tail : M.Bound W (gap v P) s C)
    (h : M.PerSelection W (gap v A)) (F : ℕ → Finset Φ)
    (sub : ∀ n, ∀ x ∈ F n, x ∈ M.listed n) :
    (narrow M F).Limited W (gap v P) := by
  have short : (narrow M F).Bound W (gap v P) s C :=
    fun p hp => tail p (fun n x e => sub n x (hp n x e))
  apply short.limited
  intro i
  choose! B pos cost using fun x hx => h.one i x (sub i x hx)
  let L (x : Φ) := B x + M.volume i * |A i x - P i x|
  have nn (x : Φ) (hx : x ∈ F i) : 0 ≤ L x :=
    add_nonneg (pos x hx) (mul_nonneg (M.nonneg i) (abs_nonneg _))
  refine ⟨∑ x ∈ F i, L x, Finset.sum_nonneg nn, fun w hw x hx => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum nn (show x ∈ F i from hx))
  apply le_trans (mul_le_mul_of_nonneg_left
    (abs_sub_le (v w x) (A i x) (P i x)) (M.nonneg i))
  rw [mul_add]
  exact add_le_add (cost x hx w hw) le_rfl

/-- One fixed selection controls all profits for a single-claim schedule. -/
theorem PerSelection.single_safe (h : M.PerSelection W (gap v P)) :
    IsLogicalInductorStream W v M.single.traders P := by
  intro U hu expl
  have ex (i : ℕ) : ∃ o : Option Φ, (∀ x, o = some x → x ∈ M.listed i) ∧
      ∀ w, |dayProfit P v U w i| ≤ M.fee (gap v P w i) i o := by
    by_cases hz : U i = 0
    · exact ⟨none, by simp [dayProfit, hz, fee]⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ((hu i).2.antisymm
      (Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hz)))
    have allowed := M.fits_single.upper i _ (hu i)
    refine ⟨some x, fun y e => allowed.1 y (by simp [hx, Option.some.inj e]), fun w => ?_⟩
    apply order_bound allowed (abs_nonneg (v w x - P i x))
    intro y hy
    obtain rfl := Finset.mem_singleton.mp (hx ▸ hy : y ∈ ({x} : Finset Φ))
    exact le_rfl
  choose p hp cost using ex
  obtain ⟨B, hb⟩ := h p hp
  obtain ⟨N, w, hw, gt⟩ := expl.2 B
  exact gt.not_ge ((Finset.sum_le_sum
    (fun i _ => (le_abs_self _).trans (cost i w))).trans (hb N w hw))

theorem Fits.reference (fit : M.Fits K) (side : M.OneSided W v A)
    (safe : IsLogicalInductorStream W v K.traders A) :
    M.PerSelection W (gap v A) := by
  intro p hp
  obtain ⟨T, ht, _, profit⟩ := fit.realize side hp
  have low : BoundedBelowStream W v A T :=
    ⟨0, fun n w hw => by rw [neg_zero, profit n w hw]; exact charge_nonneg ..⟩
  by_contra! high
  apply safe T ht
  refine ⟨low, fun B => ?_⟩
  obtain ⟨n, w, hw, gt⟩ := high B
  exact ⟨n, w, hw, by rwa [profit n w hw]⟩

variable [Archimedean R]

/-- Arbitrary, possibly unbounded quotes and payoffs. This also shows that
trade in one listed claim per date tests exactly the same markets as trade in
arbitrary mixtures of listed claims under the same daily cap. -/
theorem Fits.selection_iff (fit : M.Fits K) (side : M.OneSided W v A)
    (pay : M.Resolves W v A) :
    IsLogicalInductorStream W v K.traders P ↔ M.PerSelection W (gap v P) := by
  constructor
  · intro safe p hp
    obtain ⟨_, _, bound⟩ := fit.tail side pay safe
    have ref := fit.reference side ((Exposure.protects_iff (fit.settles pay)).mp safe).1
    let F (n : ℕ) := (p n).toFinset
    have sub (i : ℕ) (x : Φ) (hx : x ∈ F i) : x ∈ M.listed i :=
      hp i x (by simpa [F] using hx)
    obtain ⟨B, hb⟩ := narrow_limited bound ref F sub
    have sel : (narrow M F).Selects p := fun i x e =>
      (show x ∈ F i from by simp [F, e])
    exact ⟨B, hb p sel (by simp)⟩
  · intro h U hu expl
    obtain ⟨_, _, bound⟩ := M.fits_single.tail side pay h.single_safe
    let F (n : ℕ) := (U n).support
    have sub (n : ℕ) := (fit.upper n (U n) (hu n)).1
    have limited := narrow_limited bound h F sub
    have member : U ∈ (narrow M F).full.traders :=
      fun n => ⟨fun _ hx => hx, (fit.upper n _ (hu n)).2⟩
    exact limited.protects (narrow M F).fits_full U member expl

/-- Existence with arbitrary unbounded menus and payoffs. -/
theorem Fits.exists_selection_iff (fit : M.Fits K) (side : M.OneSided W v A)
    (pay : M.Resolves W v A) :
    (∃ P, IsLogicalInductorStream W v K.traders P) ↔ M.PerSelection W (gap v A) :=
  (Exposure.exists_iff (fit.settles pay)).trans (fit.selection_iff side pay)

end Rati.LogicalInduction.Exposure.Menu
