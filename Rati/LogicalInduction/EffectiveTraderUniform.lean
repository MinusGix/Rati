/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderPlay
import Rati.LogicalInduction.EffectiveTraderExistence

/-!
# Simultaneous protection against rules regular in the current discount

At each fixed valid history a rule is uniformly continuous in the new
discount on the rational unit interval. No continuity in the past, common
modulus, bound on quantities or computability of the rule is required.

Rational linear interpolation by finite price expressions gives an
adaptive policy with summable daily errors. Its profit differs by a
bounded amount from that of the rule, uniformly across all unit prices,
worlds and horizons. Thus one complete rational market can protect all
computable schedules and any prescribed countable family of these rules.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open Adaptive OpenFrontier
open ExpressibleFeature (ctsIndGtFeature)

/-- A separate uniform modulus in today's rational discount for each fixed past. -/
def Regular (f : Rule) : Prop :=
  ∀ s, Valid s → ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧
    ∀ d : ℚ, 0 ≤ d → d ≤ 1 → ∀ e : ℚ, 0 ≤ e → e ≤ 1 →
      |d - e| ≤ δ → |f s d - f s e| ≤ ε

variable {f : Rule} {n k : ℕ} {h ε : ℚ} {P : Market ℕ ℚ}

/-- Extend one mesh interval at a time, staying constant to its right. -/
private def curve (n : ℕ) (g : ℚ → ℚ) (h : ℚ) : ℕ → ExpressibleFeature ℕ ℚ
  | 0 => .const (g 0)
  | k + 1 => .add (curve n g h k)
      (.mul (.const (g (k * h + h) - g (k * h)))
        (ctsIndGtFeature h (.sub (.const 1) (.price n n)) (.const (k * h))))

private theorem curve_rank (n : ℕ) (g : ℚ → ℚ) (h : ℚ) (k : ℕ) :
    (curve n g h k).rank ≤ n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [curve, ExpressibleFeature.rank, ExpressibleFeature.rank_ctsIndGtFeature,
      ExpressibleFeature.rank_sub, max_le_iff]
    exact ⟨ih, Nat.zero_le _, ⟨Nat.zero_le _, le_rfl⟩, Nat.zero_le _⟩

private theorem eval_curve (P : Market ℕ ℚ) (n : ℕ) (g : ℚ → ℚ) (h : ℚ) (k : ℕ) :
    (curve n g h (k + 1)).eval P = (curve n g h k).eval P +
      (g (k * h + h) - g (k * h)) * ctsIndGt h (discount P n) (k * h) := by
  simp only [curve, ExpressibleFeature.eval, ExpressibleFeature.eval_ctsIndGtFeature,
    ExpressibleFeature.eval_sub, discount]

private theorem flat (g : ℚ → ℚ) (pos : 0 < h) (right : k * h ≤ discount P n) :
    (curve n g h k).eval P = g (k * h) := by
  induction k with
  | zero => simp [curve, ExpressibleFeature.eval]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at right ⊢
    rw [eval_curve, ctsIndGt_eq_one_of_ge pos right, ih (by linarith)]
    ring

private theorem blend {a b x t : ℚ} (left : |a - x| ≤ ε) (right : |b - x| ≤ ε)
    (lo : 0 ≤ t) (hi : t ≤ 1) : |a + (b - a) * t - x| ≤ ε := by
  rw [show a + (b - a) * t - x = (1 - t) * (a - x) + t * (b - x) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hi), abs_of_nonneg lo]
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left right lo]

private theorem curve_error (g : ℚ → ℚ) (pos : 0 < h)
    (close : ∀ x : ℚ, 0 ≤ x → x ≤ 1 → |x - discount P n| ≤ h →
      |g x - g (discount P n)| ≤ ε)
    (lo : 0 ≤ discount P n) (hi : discount P n ≤ k * h) (endpt : k * h ≤ 1) :
    |(curve n g h k).eval P - g (discount P n)| ≤ ε := by
  induction k with
  | zero =>
    rw [curve, ExpressibleFeature.eval]
    simp only [Nat.cast_zero, zero_mul] at hi
    exact close 0 le_rfl zero_le_one (by rw [le_antisymm hi lo]; simpa using pos.le)
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hi endpt
    rw [eval_curve]
    rcases le_total (discount P n) (k * h) with early | late
    · rw [ctsIndGt_eq_zero_of_le pos early, mul_zero, add_zero]
      exact ih early (by linarith)
    rw [flat g pos late]
    refine blend ?_ ?_ (ctsIndGt_nonneg ..) (ctsIndGt_le_one ..)
    · exact close _ (by positivity) (by linarith) (abs_sub_le_iff.mpr (by constructor <;> linarith))
    exact close _ (by positivity) endpt (abs_sub_le_iff.mpr (by constructor <;> linarith))

/-- A rank-bounded feature approximates the rule on the whole current price
interval. It only queries today's price of today's claim. -/
theorem Regular.feature (reg : Regular f) (n : ℕ) (s : List ℚ) (valid : Valid s)
    (pos : 0 < ε) :
    ∃ u : ExpressibleFeature ℕ ℚ, u.rank ≤ n ∧ ∀ P : Market ℕ ℚ,
      0 ≤ P n n → P n n ≤ 1 → |u.eval P - f s (discount P n)| ≤ ε := by
  obtain ⟨δ, dpos, localBound⟩ := reg s valid ε pos
  obtain ⟨m, wide⟩ := Archimedean.arch (1 : ℚ) dpos
  rw [nsmul_eq_mul] at wide
  have mp : (0 : ℚ) < m := by
    by_contra! le
    linarith [mul_nonpos_of_nonpos_of_nonneg le dpos.le]
  let width := 1 / (m : ℚ)
  have wp : 0 < width := by unfold width; positivity
  have narrow : width ≤ δ := (div_le_iff₀ mp).mpr (by rwa [mul_comm])
  have endpt : (m : ℚ) * width = 1 := mul_one_div_cancel mp.ne'
  refine ⟨curve n (f s) width m, curve_rank .., fun P lo hi => ?_⟩
  have lo' : 0 ≤ discount P n := sub_nonneg.mpr hi
  have hi' : discount P n ≤ 1 := sub_le_self _ lo
  exact curve_error _ wp (fun x hx hy near =>
    localBound x hx hy _ lo' hi' (near.trans narrow)) lo' (hi'.trans_eq endpt.symm) endpt.le

/-- Uniform approximability by these expressions characterizes regularity.
For the converse it suffices to use the approximations at day zero. -/
theorem regular_iff_feature :
    Regular f ↔ ∀ (n : ℕ) (s : List ℚ), Valid s → ∀ ε : ℚ, 0 < ε →
      ∃ u : ExpressibleFeature ℕ ℚ, u.rank ≤ n ∧ ∀ P : Market ℕ ℚ,
        0 ≤ P n n → P n n ≤ 1 → |u.eval P - f s (discount P n)| ≤ ε := by
  refine ⟨fun reg n s valid _ pos => reg.feature n s valid pos, ?_⟩
  intro app s valid ε pos
  obtain ⟨u, rank, close⟩ := app 0 s valid (ε / 3) (by positivity)
  have lip : 0 < u.lip + 1 := add_pos_of_nonneg_of_pos u.lip_nonneg zero_lt_one
  let δ := (ε / 3) / (u.lip + 1)
  have dp : 0 < δ := by unfold δ; positivity
  have cap : u.lip * δ ≤ ε / 3 := by
    calc
      _ ≤ (u.lip + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le
      _ = _ := by rw [mul_comm]; exact div_mul_cancel₀ _ lip.ne'
  refine ⟨δ, dp, fun d d0 d1 e e0 e1 near => ?_⟩
  let A : Market ℕ ℚ := fun _ _ => 1 - d
  let B : Market ℕ ℚ := fun _ _ => 1 - e
  have ua : ∀ n j, 0 ≤ A n j ∧ A n j ≤ 1 :=
    fun _ _ => ⟨sub_nonneg.mpr d1, sub_le_self _ d0⟩
  have ub : ∀ n j, 0 ≤ B n j ∧ B n j ≤ 1 :=
    fun _ _ => ⟨sub_nonneg.mpr e1, sub_le_self _ e0⟩
  have ha := close A (ua 0 0).1 (ua 0 0).2
  have hb := close B (ub 0 0).1 (ub 0 0).2
  rw [show discount A 0 = d by simp [A, discount], abs_sub_comm] at ha
  rw [show discount B 0 = e by simp [B, discount]] at hb
  have diff : |u.eval A - u.eval B| ≤ ε / 3 := by
    refine (u.abs_eval_sub_le 0 ua ub rank (fun _ h => (Nat.not_lt_zero _ h).elim)
      dp.le ?_).trans cap
    intro j _
    rw [show A 0 j - B 0 j = -(d - e) by dsimp [A, B]; ring, abs_neg]
    exact near
  linarith only [ha, hb, diff, abs_sub_le (f s d) (u.eval A) (u.eval B),
    abs_sub_le (f s d) (u.eval B) (f s e)]

private def past (n : ℕ) (h : Fin n → ℕ → ℚ) : List ℚ :=
  history (fun i => if hi : i < n then h ⟨i, hi⟩ else fun _ => 0) n

private theorem past_eq (P : Market ℕ ℚ) (n : ℕ) :
    past n (fun i => P i.val) = history P n :=
  history_congr fun i hi => by simp [hi]

/-- The policy can meet any prescribed positive daily error budget, with
one order per day and no dependence of the budget on the price path. -/
theorem Regular.daily (reg : Regular f) {r : ℕ → ℚ} (pos : ∀ n, 0 < r n) :
    ∃ p : Policy ℕ, ∀ P : Market ℕ ℚ, (∀ n, 0 ≤ P n n ∧ P n n ≤ 1) → ∀ n w,
      |dayProfit P bitPayoff (p.toTrader P) w n - dayProfit P bitPayoff (trade f P) w n| ≤
        r n := by
  have feature (n : ℕ) (s : List ℚ) : ∃ u : ExpressibleFeature ℕ ℚ,
      u.rank ≤ n ∧ (Valid s → ∀ P : Market ℕ ℚ, 0 ≤ P n n → P n n ≤ 1 →
        |u.eval P - f s (discount P n)| ≤ r n) := by
    by_cases valid : Valid s
    · obtain ⟨u, rank, error⟩ := reg.feature n s valid (pos n)
      exact ⟨u, rank, fun _ => error⟩
    exact ⟨.const 0, Nat.zero_le _, fun h => (valid h).elim⟩
  choose u rank error using feature
  let p : Policy ℕ :=
    { day := fun n h => ⟨[(n, u n (past n h))]⟩
      causal := fun n h => max_le (rank n (past n h)) (Nat.zero_le n) }
  refine ⟨p, fun P unit n w => ?_⟩
  have today : p.toTrader P n = Finsupp.single n ((u n (history P n)).eval P) := by
    change Finsupp.single n ((u n (past n (fun i => P i.val))).eval P) + 0 = _
    rw [past_eq, add_zero]
  have scale : |bitPayoff w n - P n n| ≤ 1 := by
    obtain ⟨lo, hi⟩ := unit n
    unfold bitPayoff
    rw [abs_le]
    split <;> constructor <;> linarith
  rw [dayProfit, dayProfit, today, trade, orders, portfolioProfit_single,
    portfolioProfit_single, ← sub_mul, abs_mul, quantity]
  exact (mul_le_of_le_one_right (abs_nonneg _) scale).trans
    (error n _ (history_valid unit n) P (unit n).1 (unit n).2)

private theorem budget (pos : 0 < ε) (N : ℕ) :
    ∑ i ∈ Finset.range N, ε * (1 / 2 : ℚ) ^ (i + 1) ≤ ε := by
  have eq : (∑ i ∈ Finset.range N, ε * (1 / 2 : ℚ) ^ (i + 1)) +
      ε * (1 / 2 : ℚ) ^ N = ε := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ _ k]
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans_eq eq

/-- One policy approximates total profit to any fixed tolerance, simultaneously
on all unit-diagonal markets, all horizons and all worlds. -/
theorem Regular.policy (reg : Regular f) (pos : 0 < ε) :
    ∃ p : Policy ℕ, ∀ P : Market ℕ ℚ, (∀ n, 0 ≤ P n n ∧ P n n ≤ 1) → ∀ N w,
      |worldProfit P bitPayoff (p.toTrader P) w N - worldProfit P bitPayoff (trade f P) w N| ≤
        ε := by
  obtain ⟨p, daily⟩ := reg.daily (r := fun n => ε * (1 / 2 : ℚ) ^ (n + 1))
    (fun _ => by positivity)
  refine ⟨p, fun P unit N w => ?_⟩
  rw [worldProfit, worldProfit, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => daily P unit i w)).trans (budget pos _))

private theorem transfer {T U : Trader ℕ ℚ}
    (close : ∀ N w, |worldProfit P bitPayoff T w N - worldProfit P bitPayoff U w N| ≤ ε)
    (exploit : ExploitsStream bits bitPayoff P U) :
    ExploitsStream bits bitPayoff P T := by
  obtain ⟨⟨B, safe⟩, wins⟩ := exploit
  refine ⟨⟨B + ε, fun N w hw => ?_⟩, fun M => ?_⟩
  · linarith only [safe N w hw, (abs_le.mp (close N w)).1]
  obtain ⟨N, w, hw, gain⟩ := wins (M + ε)
  refine ⟨N, w, hw, ?_⟩
  linarith only [gain, (abs_le.mp (close N w)).1]

/-- The market can include any further countable collection of adaptive
policies alongside the regular rules and the computable schedules. -/
theorem regular_with_policies {C : Set Rule} {D : Set (Policy ℕ)}
    (count : C.Countable) (reg : ∀ f ∈ C, Regular f) (policies : D.Countable) :
    ∃ P : Market ℕ ℚ, Complete.SatisfiesCompleteLIA bits bitPayoff P ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P ∧
      IsLogicalInductorStream bits bitPayoff ((fun f : Rule => trade f P) '' C) P ∧
      IsLogicalInductorStream bits bitPayoff ((fun p : Policy ℕ => p.toTrader P) '' D) P := by
  have : Countable C := Set.countable_coe_iff.mpr count
  choose p close using fun f : C => (reg f.val f.property).policy zero_lt_one
  have family := (Set.countable_range p).union policies
  have live : bits.limit.Nonempty :=
    ⟨fun _ => true, Set.mem_iInter.mpr (fun _ _ _ => rfl)⟩
  have unit : ∀ w ∈ bits.atDay 0, ∀ x, 0 ≤ bitPayoff w x ∧ bitPayoff w x ≤ 1 := by
    intro w _ x
    unfold bitPayoff
    split <;> simp
  obtain ⟨P, core, safe, extra⟩ := complete_exists unit live family
  refine ⟨P, core, safe, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ exploit
    let i : C := ⟨f, hf⟩
    exact extra _ ⟨p i, .inl ⟨i, rfl⟩, rfl⟩
      (transfer (close i P (fun n => core.unit n n)) exploit)
  rintro _ ⟨q, hq, rfl⟩
  exact extra _ ⟨q, .inr hq, rfl⟩

/-- One complete market protects all computable schedules and every rule
in a prescribed countable regular family. -/
theorem regular_exists {C : Set Rule} (count : C.Countable) (reg : ∀ f ∈ C, Regular f) :
    ∃ P : Market ℕ ℚ, Complete.SatisfiesCompleteLIA bits bitPayoff P ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P ∧
      IsLogicalInductorStream bits bitPayoff ((fun f : Rule => trade f P) '' C) P := by
  obtain ⟨P, core, safe, rules, _⟩ := regular_with_policies count reg Set.countable_empty
  exact ⟨P, core, safe, rules⟩

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
