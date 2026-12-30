/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPool
import Rati.LogicalInduction.UniversalFixed

/-!
# When is there protection from day zero?

The eventual criterion allows a single arbitrage at an early date.
Demanding a finite capital factor from the beginning removes exactly
that freedom. Early one-day constants can each be paid once, by
multiplying their gross factors.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}

/-- Attach one earlier trading day, paying that day's gross capital
factor once. There is no completeness or survival assumption. -/
theorem WealthAt.prepend (later : WealthAt W eval P (m + 1) K)
    (today : Centered (W.atDay m) eval (P m) L) (hk : 0 ≤ K) (hl : 0 ≤ L) :
    WealthAt W eval P m ((L+1)*(K+1)-1) := by
  intro T late n risk w hw
  rcases lt_or_ge n m with early | hn
  · rw [quiet late early]
    nlinarith
  have eq (v) : (∑ j ∈ Finset.range (m+1), dayProfit P eval T v j) =
      portfolioProfit P eval (T m) v m := by
    rw [Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi => ?_ : ∀ i ∈ Finset.range m, dayProfit P eval T v i = 0),
      zero_add]
    · rfl
    simp [dayProfit, late i (Finset.mem_range.mp hi)]
  have lim (v) (hv : v ∈ W.atDay m) : portfolioProfit P eval (T m) v m ≤ L := by
    apply today (T m) _ v hv
    intro z hz
    exact (risk m hn z hz).trans_eq (eq z)
  rcases hn.eq_or_lt with same | lt
  · subst n
    exact (eq w).le.trans ((lim w hw).trans (by nlinarith))
  let U := fun i => (L+1)⁻¹ • shiftTrader (m+1) T i
  have pos : 0 < L + 1 := by positivity
  have start (i) (hi : i < m + 1) : U i = 0 := by
    simp [U, shiftTrader, (Nat.le_of_lt_succ hi).not_gt]
  have valid (i) (hi : i ≤ n) (v) (hv : v ∈ W.atDay i) :
      -1 ≤ worldProfit P eval U v i := by
    rcases lt_or_ge i (m+1) with before | after
    · rw [quiet start before]; simp
    unfold U
    rw [worldProfit_smul, worldProfit_shiftTrader_eq_sub P eval (m+1) T v after, eq,
      inv_mul_eq_div, le_div_iff₀ pos]
    linarith [lim v (W.anti (Nat.le_of_lt after) hv), risk i hi v hv]
  have pay := later U start n valid w hw
  unfold U at pay
  rw [worldProfit_smul, worldProfit_shiftTrader_eq_sub P eval (m+1) T w lt, eq,
    inv_mul_eq_div, div_le_iff₀ pos] at pay
  linarith [lim w (W.anti hn hw)]

theorem WealthAt.prefix (later : WealthAt W eval P m (G - 1)) (one : 1 ≤ G)
    (daily : ∀ i < m, Centered (W.atDay i) eval (P i) (u i - 1))
    (start : ∀ i < m, 1 ≤ u i) :
    WealthAt W eval P 0 ((∏ i ∈ Finset.range m, u i) * G - 1) := by
  induction m generalizing G with
  | zero => simpa using later
  | succ i ih =>
    have early := start i (Nat.lt_succ_self i)
    have next := later.prepend (daily i (Nat.lt_succ_self i)) (sub_nonneg.mpr one)
      (sub_nonneg.mpr early)
    rw [sub_add_cancel, sub_add_cancel] at next
    rw [Finset.prod_range_succ, mul_assoc]
    exact ih next (one_le_mul_of_one_le_of_one_le early one)
      (fun _ h => daily _ (Nat.lt_succ_of_lt h)) (fun _ h => start _ (Nat.lt_succ_of_lt h))

/-- Having a finite factor on every date is necessary and sufficient
for a safe market to have some bound starting at date zero. -/
theorem start_iff [Archimedean R] :
    (∃ G, 1 ≤ G ∧ WealthAt W eval P 0 (G - 1)) ↔
      IsLogicalInductorStream W eval Set.univ P ∧
        ∀ i, ∃ K, Centered (W.atDay i) eval (P i) K := by
  constructor
  · rintro ⟨G, _, cap⟩
    have center (i : ℕ) := one_day_of_wealth cap (Nat.zero_le i)
    exact ⟨cap.protects (fun i => (center i).finiteUpside), fun i => ⟨_, center i⟩⟩
  rintro ⟨safe, daily⟩
  obtain ⟨m, K, nn, h⟩ := growth_iff.mp safe |>.2
  choose k hday using daily
  let u (i) := max 0 (k i) + 1
  have one (i) : 1 ≤ u i := le_add_of_nonneg_left (le_max_left ..)
  have centers (i : ℕ) : Centered (W.atDay i) eval (P i) (u i - 1) := by
    unfold u
    rw [add_sub_cancel_right]
    exact fun q risk w hw => (hday i q risk w hw).trans (le_max_right ..)
  have cap : WealthAt W eval P m (K+1-1) := by simpa using h.wealth nn
  have kg : 1 ≤ K+1 := le_add_of_nonneg_left nn
  exact ⟨_, one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ (fun i _ => one i)) kg,
    cap.prefix kg (fun i _ => centers i) (fun i _ => one i)⟩

end Rati.LogicalInduction.Universal
