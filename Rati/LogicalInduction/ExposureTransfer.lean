/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ExposureSettlement

/-!
# When does a change of prices preserve logical induction?

A change of price creates a deterministic cash flow on any fixed schedule.
If that flow is small on late sequences with unit-size profit, a first-crossing
argument compares unit risk budgets at the two prices. The test may measure
profit in either market. A bounded cash flow on each finite prefix handles
the initial segment, even for claims with unbounded payoffs.

For a reference price to which every order settles, this gives a converse
to the necessary condition in `ExposureSettlement`.
-/

namespace Rati.LogicalInduction.Exposure

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {W : WorldStream World} {v : World → Φ → R}
    {K : Rules Φ R} {A P Q : Market Φ R} {s t N : ℕ} {δ C : R} {T : Trader Φ R}

omit [IsStrictOrderedRing R] in
theorem Close.symm (h : Close W v K A P Q s δ) : Close W v K A Q P s δ := by
  intro U hu idle n live risk
  rw [difference_comm, abs_neg]
  exact h U hu idle n live risk

theorem Close.scaled (h : Close W v K A P Q s δ) {a : R} (ha : 1 ≤ a)
    (hk : T ∈ K.traders) (idle : ∀ i < s, T i = 0)
    (live : (W.atDay N).Nonempty)
    (size : ∀ i ≤ N, ∀ w ∈ W.atDay i, |worldProfit A v T w i| ≤ a) :
    |difference P Q T N| ≤ a * δ := by
  have hp := zero_lt_one.trans_le ha
  have hr : |a⁻¹| = a⁻¹ := abs_of_pos (inv_pos.mpr hp)
  apply (inv_mul_le_iff₀ hp).mp
  rw [← hr, ← abs_mul, ← difference_smul]
  refine h _ (fun n => K.scale n _ (hk n) _ (inv_pos.mpr hp).le (inv_le_one_of_one_le₀ ha))
    (fun i hi => by simp [idle i hi]) _ live ?_
  intro i hi w hw
  rw [worldProfit_smul, abs_mul, hr, inv_mul_le_iff₀ hp, mul_one]
  exact size i hi w hw

/-- Suppose the change of price moves the profit of late unit sequences by at most
`1/(4(C+1))`. On a sequence risking one at the new price, the discrepancy can
never exceed one. At a first crossing of size `d`, old risk would be at most
`a = 2+d`. Thus profits at *both* prices are bounded in absolute value by
`a(C+1)` and the discrepancy itself is at most `a/4`. -/
theorem Cap.transfer (h : Cap W v K P s C) (hC : 1 ≤ C)
    (ref : A = P ∨ A = Q)
    (close : Close W v K A Q P t (1 / (4 * (C + 1)))) :
    Cap W v K Q (max s t) (2*C + 1) := by
  intro U hu idle N risk w hw
  have left : ∀ i < s, U i = 0 := fun i hi => idle i (hi.trans_le (le_max_left _ _))
  have right : ∀ i < t, U i = 0 := fun i hi => idle i (hi.trans_le (le_max_right _ _))
  have bounded (n : ℕ) (hn : n ≤ N) : |difference Q P U n| ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let a := 2 + |difference Q P U n|
      have ha : 1 ≤ a := by unfold a; linarith [abs_nonneg (difference Q P U n)]
      have size (i : ℕ) (hi : i ≤ n) : |difference Q P U i| ≤ a - 1 := by
        rcases hi.eq_or_lt with rfl | hi
        · unfold a; linarith
        · unfold a; linarith [ih i hi (hi.le.trans hn), abs_nonneg (difference Q P U n)]
      have low (i : ℕ) (hi : i ≤ n) (u : World) (hu' : u ∈ W.atDay i) :
          -a ≤ worldProfit P v U u i := by
        have d := (abs_le.mp (size i hi)).2
        rw [difference_eq v u] at d
        linarith [risk i (hi.trans hn) u hu']
      have mul : a ≤ a*C := le_mul_of_one_le_right (zero_le_one.trans ha) hC
      have both (i : ℕ) (hi : i ≤ n) (u : World) (hu' : u ∈ W.atDay i) :
          |worldProfit A v U u i| ≤ a*(C+1) := by
        have big := h.scaled ha hu left (fun j hj => low j (hj.trans hi)) hu'
        have d := (abs_le.mp (size i hi)).2
        rw [difference_eq v u] at d
        rcases ref with rfl | rfl
        · rw [abs_le]
          constructor <;> linarith [low i hi u hu']
        · rw [abs_le]
          constructor <;> linarith [risk i (hi.trans hn) u hu']
      have pos : 0 < C+1 := by linarith
      have large : 1 ≤ a*(C+1) := by linarith
      have d := close.scaled large hu right ⟨w, W.anti hn hw⟩ both
      rw [show a*(C+1)*(1 / (4 * (C + 1))) = a/4 by field_simp] at d
      unfold a at d
      linarith
  have low (i : ℕ) (hi : i ≤ N) (u : World) (hu' : u ∈ W.atDay i) :
      -(2:R) ≤ worldProfit P v U u i := by
    have d := (abs_le.mp (bounded i hi)).2
    rw [difference_eq v u] at d
    linarith [risk i hi u hu']
  have d := (abs_le.mp (bounded N le_rfl)).2
  rw [difference_eq v w] at d
  linarith [h.scaled (show (1:R) ≤ 2 by norm_num) hu left low hw]

/-- If *some* market is safe, the initial segment of any bounded-risk schedule
has bounded upside at any price. The finite change of cost is world-independent. -/
theorem initial (safe : IsLogicalInductorStream W v K.traders P)
    (hk : T ∈ K.traders) {r : R}
    (risk : ∀ i, ∀ w ∈ W.atDay i, -r ≤ worldProfit Q v T w i) (s : ℕ) :
    ∃ L, ∀ i ≤ s, ∀ w ∈ W.atDay i, worldProfit Q v T w i ≤ L := by
  let U : Trader Φ R := fun i => if i ≤ s then T i else 0
  have ok : U ∈ K.traders := by
    intro i
    unfold U
    split
    · exact hk i
    · exact K.zero i
  let D := ∑ i ∈ Finset.range (s+1), |difference P Q T i|
  have bound (i : ℕ) (hi : i ≤ s) (w : World) :
      |worldProfit P v T w i - worldProfit Q v T w i| ≤ D := by
    rw [← difference_eq]
    exact Finset.single_le_sum (f := fun j => |difference P Q T j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have low : BoundedBelowStream W v P U := by
    refine ⟨r + D, fun i w hw => ?_⟩
    unfold U
    rw [Universal.stopped]
    have lo := (abs_le.mp (bound _ (min_le_right i s) w)).1
    linarith [risk _ w (W.anti (min_le_left i s) hw)]
  have high : ¬ UnboundedAboveStream W v P U := fun big => safe _ ok ⟨low, big⟩
  unfold UnboundedAboveStream at high
  push Not at high
  obtain ⟨L, hL⟩ := high
  refine ⟨L + D, fun i hi w hw => ?_⟩
  have top := hL i w hw
  unfold U at top
  rw [Universal.stopped, min_eq_left hi] at top
  linarith [(abs_le.mp (bound i hi w)).1]

/-- Transfer a tail bound to all dates using safety at any comparison price.
There is no uniform boundedness assumption on asset payoffs or on quotations. -/
theorem Cap.protects (cap : Cap W v K Q s C) (safe : IsLogicalInductorStream W v K.traders P) :
    IsLogicalInductorStream W v K.traders Q := by
  rintro U hu ⟨⟨r, risk⟩, big⟩
  obtain ⟨L, hL⟩ := initial safe hu risk s
  let a := max 1 (r+L)
  have ha : 1 ≤ a := le_max_left _ _
  let V := shiftTrader (s+1) U
  have ok : V ∈ K.traders := by
    intro i
    unfold V shiftTrader
    split
    · exact hu i
    · exact K.zero i
  have idle : ∀ i < s, V i = 0 := by
    intro i hi
    exact ite_eq_right (by omega)
  have low (i : ℕ) (w : World) (hw : w ∈ W.atDay i) : -a ≤ worldProfit Q v V w i := by
    rcases lt_or_ge i (s+1) with hi | hi
    · rw [show worldProfit Q v V w i = 0 from worldProfit_shiftTrader_lt _ _ _ _ _ hi]
      linarith
    unfold V
    rw [worldProfit_shiftTrader_eq_sub _ _ _ _ _ hi]
    change -a ≤ worldProfit Q v U w i - worldProfit Q v U w s
    linarith [risk i w hw, hL s le_rfl w (W.anti (by omega : s ≤ i) hw),
      show r+L ≤ a from le_max_right _ _]
  obtain ⟨n, w, hw, high⟩ := big (max L (L + a*C))
  by_cases hn : n ≤ s
  · exact high.not_ge ((hL n hn w hw).trans (le_max_left _ _))
  have upper := cap.scaled ha ok idle (fun i _ => low i) hw
  unfold V at upper
  rw [worldProfit_shiftTrader_eq_sub _ _ _ _ _ (by omega : s + 1 ≤ n)] at upper
  change worldProfit Q v U w n - worldProfit Q v U w s ≤ a*C at upper
  apply high.not_ge
  exact (show worldProfit Q v U w n ≤ L + a*C by
    linarith [hL s le_rfl w (W.anti (by omega : s ≤ n) hw)]).trans (le_max_right _ _)

variable [Archimedean R]

/-- Either market can supply the exposure test. -/
theorem stable_transfer (small : Stable W v K A P) :
    IsLogicalInductorStream W v K.traders P ↔ IsLogicalInductorStream W v K.traders A := by
  constructor
  · intro safe
    obtain ⟨s, B, hB, cap⟩ := Universal.tail_bound K.zero K.scale safe
    obtain ⟨t, ht⟩ := small (1/(4*(B+1))) (by positivity)
    exact ((show Cap W v K P s B from cap).transfer hB (Or.inr rfl) ht.symm).protects safe
  · intro safe
    obtain ⟨s, B, hB, cap⟩ := Universal.tail_bound K.zero K.scale safe
    obtain ⟨t, ht⟩ := small (1/(4*(B+1))) (by positivity)
    exact ((show Cap W v K A s B from cap).transfer hB (Or.inl rfl) ht).protects safe

/-- A market protects all allowed schedules exactly when the settlement market
does and the price change is small on late bounded sequences. -/
theorem protects_iff (st : Settles W v K A) :
    IsLogicalInductorStream W v K.traders P ↔
      IsLogicalInductorStream W v K.traders A ∧ Stable W v K A P := by
  constructor
  · intro safe
    obtain ⟨s, B, _, cap⟩ := Universal.tail_bound K.zero K.scale safe
    have small := stable_of_cap st (show Cap W v K P s B from cap)
    exact ⟨(stable_transfer small).mp safe, small⟩
  · rintro ⟨safe, small⟩
    exact (stable_transfer small).mpr safe

/-- If every allowed order settles at `A`, a safe market exists iff
quoting `A` itself is safe. This includes two-sided interim risk. -/
theorem exists_iff (st : Settles W v K A) :
    (∃ P, IsLogicalInductorStream W v K.traders P) ↔
      IsLogicalInductorStream W v K.traders A :=
  ⟨fun ⟨_, h⟩ => ((protects_iff st).mp h).1, fun h => ⟨A, h⟩⟩

end Rati.LogicalInduction.Exposure
