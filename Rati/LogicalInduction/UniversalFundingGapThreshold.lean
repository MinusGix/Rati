/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFundingGapReserve
import Rati.LogicalInduction.UniversalExtension

/-!
# The distinction between a minimum and an infimum for funding

Over an Archimedean field a near-maximum parameter supplies a certificate
for any gross budget strictly above four. Conversely the two-step strategy
of trading overnight and then buying one share forces a budget of at least
four. No uniform gap in achievable budgets can explain the failure at four.
-/

namespace Rati.LogicalInduction.Universal.FundingGap.Family

open Rati.LogicalInduction.Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (A : Family R) {G r : R}

private theorem carry_of_wealth (cap : WealthAt A.stream payoff (prices R) 0 (G - 1))
    (pos : 0 < G) (hr : r ∈ A.points) :
    Carries (A.stream.atDay 0) payoff (prices R 0) (prices R 1) (4 * r / G) := by
  have rp : 0 < r := by linarith [A.lower r hr]
  apply (Universal.carries_iff (A.admissible 0) (A.nonempty 0) (by positivity)).mpr
  intro q risk up
  let H : Trader Unit R := fun i => if i = 0 then q else Finsupp.single () 1
  have safe (i) (_ : i ≤ 1) : UnitRisk A.stream payoff (prices R) i (H i) := by
    cases i with
    | zero => exact risk
    | succ i =>
      intro z hz
      simpa [H, profit_value, payoff, prices] using (A.later hz).1
  have rise (i) (hi : i < 1) : 0 ≤ tick (prices R) i (H i) := by
    have : i = 0 := by omega
    subst i
    exact up
  have gross : 1 + portfolioProfit (prices R) payoff (H 1) (4 * r - 1) 1 = 4 * r := by
    simp [H, profit_value, payoff, prices]
  have bound := GrowthAt.of_wealth cap 1 (by decide) H (by simp) safe rise _ (A.later_end hr)
  rw [capital_succ, capital_zero, one_mul, gross, add_sub_cancel] at bound
  rw [div_mul_eq_mul_div, div_le_iff₀ pos, one_mul, mul_comm]
  exact bound

private theorem later_center (n : ℕ) (cover : ∀ s ∈ A.points, 4 * s ≤ G) :
    Centered (A.stream.atDay (n + 1)) payoff (prices R (n + 1)) (G - 1) := by
  intro q risk w hw
  have lo := risk _ (A.common _ (by norm_num) (le_rfl : (1 : R) ≤ 1))
  have hi := risk _ (A.common _ (le_rfl : (-1 : R) ≤ -1) (by norm_num))
  simp only [profit_value, scalar_value, prices, payoff, Nat.succ_ne_zero, ↓reduceIte,
    mul_zero, sub_zero] at lo hi ⊢
  have size : |q ()| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨low, s, hs, high⟩ := A.later hw
  have width : |w| ≤ G - 1 := by
    rw [abs_le]
    constructor <;> linarith [A.lower s hs, cover s hs]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg w) size).trans width)

private theorem funded_of_cover (large : 4 ≤ G) (hr : r ∈ A.points)
    (cover : ∀ s ∈ A.points, 4 * s ≤ G * r) :
    ∃ u, u 0 = 1 ∧ Funded A.stream payoff (prices R) u (1 / G) := by
  let u := fun i : ℕ => if i = 0 then 1 else r
  have center (i) : Centered (A.stream.atDay i) payoff (prices R i) (G * u i - 1) := by
    cases i with
    | zero =>
      simp only [u, ↓reduceIte, mul_one]
      exact fun q risk w hw => (one_day_of_wealth A.wealth le_rfl q risk w hw).trans
        (sub_le_sub large le_rfl)
    | succ n => exact A.later_center n cover
  refine ⟨u, rfl, fun i => ?_, ?_, ?_⟩
  · unfold u
    split <;> linarith [A.lower r hr]
  · intro i q b low
    cases i with
    | zero => simpa [u] using (A.carry_point hr).2 q b low
    | succ i => simp [u, prices]
  intro i q b low w hw
  have lim := centered_floor_iff.mp (center i) q b low w hw
  rw [sub_add_cancel, mul_assoc] at lim
  rwa [one_div, inv_mul_eq_div, div_le_iff₀' (by linarith : 0 < G)]

variable [Archimedean R]

/-- Reinvesting arbitrary overnight gains into one long share is
sufficient to force the sharp budget. -/
theorem wealth_iff :
    WealthAt A.stream payoff (prices R) 0 (G - 1) ↔ 4 ≤ G := by
  refine ⟨fun cap => ?_, fun large T quiet n risk w hw =>
    (A.wealth T quiet n risk w hw).trans (sub_le_sub large le_rfl)⟩
  have nn := BooleanFrontier.centered_nonneg (one_day_of_wealth cap le_rfl) (A.nonempty 0)
  have pos : 0 < G := by linarith
  by_contra! lt
  let ε := (4 - G) / 8
  have ep : 0 < ε := by unfold ε; linarith
  obtain ⟨r, hr, close⟩ := near_max A.live ⟨_, fun _ h => A.upper _ h⟩ ep
  have bound : 4 * r / G ≤ r + ε := A.carry_bound (A.carry_of_wealth cap pos hr)
    (fun _ h => close _ h)
  rw [div_le_iff₀ pos] at bound
  have low := mul_le_mul_of_nonneg_right (A.lower r hr) (sub_pos.mpr lt).le
  have high := mul_lt_mul_of_pos_left lt ep
  unfold ε at bound high
  linarith only [bound, low, high]

/-- Any positive slack in the gross budget restores funding. -/
theorem funded_of_gt (large : 4 < G) :
    ∃ u, u 0 = 1 ∧ Funded A.stream payoff (prices R) u (1 / G) := by
  obtain ⟨r, hr, close⟩ := near_max A.live ⟨_, fun _ h => A.upper _ h⟩
    (show 0 < (G - 4) / 8 by linarith)
  refine A.funded_of_cover large.le hr fun s hs => ?_
  linarith only [close s hs, mul_le_mul_of_nonneg_left (A.lower r hr) (sub_pos.mpr large).le]

theorem funded_iff (one : 1 ≤ G) :
    (∃ u, u 0 = 1 ∧ Funded A.stream payoff (prices R) u (1 / G)) ↔
      4 < G ∨ (G = 4 ∧ ∃ t, IsLUB A.points t) := by
  constructor
  · rintro ⟨u, first, cert⟩
    have pos := zero_lt_one.trans_le one
    have cap := cert.wealth (one_div_pos.mpr pos) (by rw [first]; exact (div_le_one pos).mpr one)
    rw [first, one_div, one_div, inv_inv] at cap
    rcases (A.wealth_iff.mp cap).eq_or_lt with eq | lt
    · subst G
      exact .inr ⟨rfl, _, A.lub_of_funded first cert⟩
    exact .inl lt
  rintro (large | ⟨rfl, lub⟩)
  · exact A.funded_of_gt large
  exact A.funded_iff_lub.mpr lub

end Rati.LogicalInduction.Universal.FundingGap.Family
