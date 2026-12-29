/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupScanWindow

/-!
# A necessary bound on shrinkage between scan rounds

If a computable schedule cannot bound shrinkage, choose later and later
rounds with increasingly severe losses of spread on enabled claims.
For the duration of each selected round a safe target quotes a small
multiple of one possible payoff vector. These multiples decrease
geometrically. Each stale snapshot then violates a unit-spread bound
at the end of its publication, even with exact replies.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {W : WorldStream (ℕ → ℚ)} {P Q : Market ℕ ℚ} {q : Portfolio ℕ ℚ}
  {m n k i j : ℕ} {block wait : ℕ → ℕ} {C d : ℚ}

namespace Shrinkage

private def weight (r : ℕ) : ℚ := (1 / 2 : ℚ) ^ (r + 3)

private theorem positive (r : ℕ) : 0 < weight r := by unfold weight; positivity

private theorem decays : Antitone weight :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right h 3)

private theorem halves (r : ℕ) : weight (r + 1) = weight r / 2 := by
  rw [weight, weight, show r + 1 + 3 = r + 3 + 1 by omega, pow_succ]
  ring

private theorem small (r : ℕ) : weight r ≤ 1 / 8 :=
  (decays (Nat.zero_le r)).trans (by norm_num [weight])

/-- A signed extremal world can witness any strict failure of a spread bound.
Every nonzero coordinate has magnitude one, so clipping it is avoidable. -/
private theorem corner (boxes : Boxes W) {r : ℕ}
    (bad : ¬ Spread (W.atDay i) eval q (2 / weight r)) :
    ∃ v ∈ W.atDay i, (∀ j, v j = 0 ∨ |v j| = 1) ∧ 1 < weight r * value v q := by
  unfold Spread at bad
  push Not at bad
  obtain ⟨u, hu, z, hz, high⟩ := bad
  have gap : 2 < (value u q - value z q) * weight r := (div_lt_iff₀ (positive r)).mp high
  have pick : ∃ w ∈ W.atDay i, 1 < weight r * value w q := by
    by_cases h : 1 < weight r * value u q
    · exact ⟨u, hu, h⟩
    refine ⟨-z, boxes.symm _ _ hz, ?_⟩
    have neg : value (-z) q = -value z q := by
      simpa [value_zero_left] using value_sub_left 0 z q
    rw [neg]
    linarith only [gap, h]
  obtain ⟨w, hw, large⟩ := pick
  let v (j : ℕ) : ℚ := if w j = 0 then 0 else if q j < 0 then -1 else 1
  have unit (j) : v j = 0 ∨ |v j| = 1 := by
    unfold v
    split_ifs <;> simp
  have live : v ∈ W.atDay i :=
    boxes.fill i w hw v (fun j => by rcases unit j with h | h <;> simp [h])
      (fun j h => by simp [v, h])
  refine ⟨v, live, unit, large.trans_le (mul_le_mul_of_nonneg_left ?_ (positive _).le)⟩
  simp only [value, Finsupp.sum]
  refine sum_le_sum fun j _ => ?_
  have bounds := abs_le.mp (boxes.cube i w hw j)
  unfold v
  split
  · next h => rw [h]
  split
  · exact mul_le_mul_of_nonpos_left bounds.1 (le_of_lt ‹_›)
  exact mul_le_mul_of_nonneg_left bounds.2 (le_of_not_gt ‹_›)

private structure Witness (W : WorldStream (ℕ → ℚ)) (block : ℕ → ℕ) where
  round : ℕ → ℕ
  test : Trader ℕ ℚ
  world : ℕ → ℕ → ℚ
  strict : StrictMono round
  late : ∀ r, r + 3 < round r
  seen : ∀ r, ∀ j ∈ (test r).support, block j ≤ round r
  live : ∀ r, world r ∈ W.atDay (roundEnd (round r))
  unit : ∀ r j, world r j = 0 ∨ |world r j| = 1
  width : ∀ r, Spread (W.atDay (roundEnd (round r + 1))) eval (test r) 1
  large : ∀ r, 1 < weight r * value (world r) (test r)

private theorem select (boxes : Boxes W) (eff : Computable block) (mono : Monotone block)
    (bad : ¬ WindowBound W) : Nonempty (Witness W block) := by
  unfold WindowBound WindowEstimate at bad
  push Not at bad
  have next (r t : ℕ) : ∃ k ≥ t, r + 3 < k ∧ ∃ q : Portfolio ℕ ℚ,
      (∀ j ∈ q.support, block j ≤ k) ∧ Spread (W.atDay (roundEnd (k + 1))) eval q 1 ∧
      ∃ v ∈ W.atDay (roundEnd k), (∀ j, v j = 0 ∨ |v j| = 1) ∧ 1 < weight r * value v q := by
    let wait (m : ℕ) := max (block m) (max (r + 4) t)
    have comp : Computable wait := Primrec.nat_max.to_comp.comp eff (.const _)
    have one : 1 ≤ 2 / weight r := (le_div_iff₀ (positive r)).mpr (by linarith [small r])
    obtain ⟨m, k, after, q, sub, width, fail⟩ := bad wait _ comp one
    obtain ⟨seen, delay, ready⟩ := (max_le_iff.mp after).imp_right max_le_iff.mp
    exact ⟨k, ready, delay, q, fun j hj => (mono (mem_range.mp (sub hj)).le).trans seen,
      width, corner boxes fail⟩
  choose k after late q seen width v live unit large using next
  let seed : ℕ → ℕ := Nat.rec 0 fun r t => k r t + 1
  exact ⟨⟨fun r => k r (seed r), fun r => q r (seed r), fun r => v r (seed r),
    strictMono_nat_of_lt_succ (fun r => after (r + 1) (seed (r + 1))),
    fun r => late r (seed r), fun r => seen r (seed r), fun r => live r (seed r),
    fun r => unit r (seed r), fun r => width r (seed r), fun r => large r (seed r)⟩⟩

namespace Witness

variable (D : Witness W block)

private theorem ends : StrictMono (fun r => roundEnd (D.round r) + 1) :=
  fun _ _ lt => Nat.succ_lt_succ (roundEnd_strict (D.strict lt))

/-- Use the next selected round's world until the end of that round. -/
private def stage (i : ℕ) : ℕ := intervalIndex D.ends i

private theorem stage_le : D.stage i ≤ k ↔ i ≤ roundEnd (D.round k) :=
  (intervalIndex_le D.ends i k).trans Nat.lt_succ_iff

private theorem mono : Monotone D.stage :=
  fun _ _ le => D.stage_le.mpr (le.trans (D.stage_le.mp le_rfl))

private theorem at_read (r : ℕ) (on : j < D.round r) :
    D.stage (readDate (D.round r) j) = r := by
  obtain ⟨lo, hi⟩ := read_bounds on
  rw [← roundEnd_succ] at hi
  refine le_antisymm (D.stage_le.mpr (Nat.le_of_lt_succ hi)) (le_of_not_gt fun lt => ?_)
  have past := D.stage_le.mp (le_refl (D.stage (readDate (D.round r) j)))
  have later : (D.round (D.stage (readDate (D.round r) j)) + 1) ^ 2 ≤ D.round r ^ 2 :=
    rounds.monotone (D.strict lt)
  rw [← roundEnd_succ] at later
  exact (Nat.not_succ_le_self _) (later.trans (lo.trans past))

private def market (i : ℕ) : ℕ → ℚ := weight (D.stage i) • D.world (D.stage i)

private theorem near (boxes : Boxes W) (i : ℕ) :
    Within (W.atDay i) eval 0 (D.market i) (weight (D.stage i)) := by
  have hw := W.anti (D.stage_le.mp (le_refl (D.stage i))) (D.live (D.stage i))
  have zero : (0 : ℕ → ℚ) ∈ W.atDay i :=
    boxes.fill i _ hw _ (by simp) (fun _ _ => rfl)
  simpa only [market, eval, id_eq, sub_zero, zero_add] using
    within_shift (eval := eval) (p := 0) hw zero (positive (D.stage i)).le

/-- Only a change of stage costs variation. Charge it to the drop in weight. -/
private theorem varies (boxes : Boxes W) : FiniteVariation W eval D.market := by
  let a := weight ∘ D.stage
  have down : Antitone a := decays.comp_monotone D.mono
  have cost : FiniteCost (fun i => 3 * (a i - a (i + 1))) := by
    refine ⟨fun i => mul_nonneg (by norm_num) (sub_nonneg.mpr (down (Nat.le_succ i))),
      3 * a 0, fun n => ?_⟩
    rw [← mul_sum, sum_range_sub']
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (positive (D.stage n)).le) (by norm_num)
  apply variation_of_steps (m := 0) cost
  intro i _
  rcases (D.mono (Nat.le_succ i)).eq_or_lt with eq | lt
  · have same : D.market i = D.market (i + 1) := by rw [market, market, eq]
    rw [same]
    exact Within.refl _ _ _ (cost.1 i)
  have next : Within (W.atDay i) eval 0 (D.market (i + 1)) (a (i + 1)) :=
    fun _ _ nn width => D.near boxes _ _ _ nn (width.mono (W.anti (Nat.le_succ i)))
  apply ((D.near boxes i).symm.trans next).mono
  have ratio : a (i + 1) ≤ a i / 2 := (decays lt).trans_eq (halves _)
  change a i + a (i + 1) ≤ _
  linarith

private theorem safe (boxes : Boxes W) : IsLogicalInductorStream W eval Set.univ D.market := by
  refine unrestricted_iff.mpr ⟨fun i => finiteUpside_of_bounded
    (fun j => ⟨1, fun _ hw => boxes.cube i _ hw j⟩), ⟨0, 3, by norm_num, fun i _ => ?_⟩,
    D.varies boxes⟩
  have center : Centered (W.atDay i) eval 0 1 := by
    rw [centered_floor_iff]
    intro q b low w hw
    have h : b ≤ -value w q :=
      (low (-w) (boxes.symm i w hw)).trans_eq (by
        simpa [value_zero_left] using value_sub_left 0 w q)
    rw [value_zero_left]
    change value w q - b ≤ _
    linarith only [h]
  exact center.transfer zero_le_one (D.near boxes i) (by norm_num) (by linarith [small (D.stage i)])

private theorem stale (late : ∀ j, j < block j) (r : ℕ) :
    let y := (Refresh.coordinates ℚ).truthful D.market
    value (decode block y (roundEnd (D.round r + 1))) (D.test r) =
      weight r * value (D.world r) (D.test r) := by
  intro y
  rw [← value_smul_left]
  apply value_congr
  intro j hj
  have enabled := D.seen r j hj
  have on := (late j).trans_le enabled
  let i := readDate (D.round r) j
  have reply : y i = weight r * D.world r j := by
    unfold y i
    rw [Probe.truthful_eq]
    simp only [Refresh.coordinates, Probe.questions, Probe.scan, value_single, one_mul,
      market, D.at_read r on, Pi.smul_apply, smul_eq_mul]
    simp [readDate]
  have long : r + 4 ≤ i :=
    (D.late r).trans_le ((rounds.id_le _).trans (read_bounds on).1)
  have tiny : (1 / 2 : ℚ) ^ i < weight r := by
    have h : (1 / 2 : ℚ) ^ i ≤ weight (r + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) long
    rw [halves] at h
    linarith [positive r]
  simp only [decode, Function.comp_apply, last_roundEnd, snapshot, ite_eq_left enabled,
    Pi.smul_apply, smul_eq_mul]
  change clip y i = _
  rw [clip, reply]
  rcases D.unit r j with off | full
  · simp [off]
  rw [abs_mul, abs_of_pos (positive r), full, mul_one, ite_eq_right tiny.not_ge]

private theorem fails (boxes : Boxes W) (late : ∀ j, j < block j) :
    ¬ IsLogicalInductorStream W eval Set.univ
      (decode block ((Refresh.coordinates ℚ).truthful D.market)) := by
  intro good
  obtain ⟨r, _, _, deep⟩ := depth_of_li good
  let i := roundEnd (D.round r + 1)
  have after : r ≤ i := (D.strict.id_le _).trans ((Nat.le_succ _).trans (roundEnd_strict.id_le _))
  have zero : (0 : ℕ → ℚ) ∈ W.atDay i := by
    have le : i ≤ roundEnd (D.round (r + 1)) :=
      roundEnd_strict.monotone (D.strict (Nat.lt_succ_self _))
    exact boxes.fill _ _ (W.anti le (D.live _)) _ (by simp) (fun _ _ => rfl)
  have bound := (deep i after).abs_le_spread (D.width r) zero_le_one _ zero
  simp only [eval, id_eq, value_zero_left, zero_sub, abs_neg, i] at bound
  rw [D.stale late r] at bound
  exact (D.large r).not_ge ((le_abs_self _).trans bound)

end Witness

end Shrinkage

/-- Without a window bound, any computable monotone release schedule
fails on some safe target even if the observer reports exact prices. -/
theorem counterexample_of_not_window (boxes : Boxes W) (bad : ¬ WindowBound W)
    (eff : Computable block) (mono : Monotone block) (late : ∀ j, j < block j) :
    ∃ P, IsLogicalInductorStream W eval Set.univ P ∧ ¬ IsLogicalInductorStream W eval Set.univ
      (decode block ((Refresh.coordinates ℚ).truthful P)) := by
  obtain ⟨D⟩ := Shrinkage.select boxes eff mono bad
  exact ⟨D.market, D.safe boxes, D.fails boxes late⟩

/-- A successful scan imposes a bound on shrinkage for each finite prefix. -/
theorem Program.Scan.window (scan : Scan W) (boxes : Boxes W) : WindowBound W := by
  obtain ⟨block, _, _, eff, mono, late, _, dec⟩ := scan
  by_contra bad
  obtain ⟨P, safe, fail⟩ := counterexample_of_not_window boxes bad eff mono late
  exact fail (dec.2 P safe _ ((Refresh.valid ℚ).accepts _)).1

end Rati.LogicalInduction.Universal.Groups
