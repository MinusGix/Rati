/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMovingPolicy
import Rati.LogicalInduction.EffectiveMovingGateStep
import Rati.LogicalInduction.EffectiveSignalExistence

/-!
# Simultaneous protection with a different signal each day

Use the same dense-order compiler as for a stationary signal. Now the
shift toward an opposite world is prescribed before trading starts.
A single decreasing, history-dependent rescaling of each simulated
policy pays for all the shifts against that policy's past wealth.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Adaptive Reader

variable {σ Φ World : Type*} {s : ℕ → ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}

open Finset

theorem mesh_cost : FiniteCost (fun n => (1 / 2 : ℚ) ^ n) := by
  refine ⟨fun n => (Gate.mesh_pos n).le, 2, fun n => ?_⟩
  change ∑ i ∈ range n, Gate.mesh i ≤ 2
  linarith only [Gate.mesh_sum n, Gate.mesh_pos n]

/-- Discard a finite initial segment of observations. Beyond it a
strictly positive shift at most half the interval width suffices. -/
theorem Windows.prepare (rich : Windows s) :
    ∃ (t : ℕ → ℚ → σ) (m : ℕ) (c : ℚ) (a : ℕ → ℚ),
      (∀ n ≥ m, t n = s n) ∧ 0 < c ∧ c ≤ 1 ∧ FiniteCost a ∧
      (∀ n, 0 < a n ∧ a n ≤ c / 2) ∧ ∀ n, ∃ b, Signal.DenseAnswer (t n) (a n) c b := by
  obtain ⟨c, pos, le, e, cost, dense⟩ := rich
  let a := fun n => min (c / 2) (e n + (1 / 2 : ℚ) ^ n)
  have paid : FiniteCost a :=
    (cost.add mesh_cost).of_eventually_le
      (fun n => (lt_min (half_pos pos)
        (add_pos_of_nonneg_of_pos (cost.1 n) (by positivity))).le)
      ⟨0, fun _ _ => min_le_right ..⟩
  obtain ⟨m, _, low⟩ := cost.small 0 (half_pos pos)
  let t := fun n => if m ≤ n then s n else fun _ => s n 0
  refine ⟨t, m, c, a, fun n hn => ite_eq_left hn, pos, le, paid, fun n => ?_, fun n => ?_⟩
  · exact ⟨lt_min (half_pos pos) (add_pos_of_nonneg_of_pos (cost.1 n) (by positivity)),
      min_le_left ..⟩
  unfold t
  split
  · next hn =>
    obtain ⟨b, ok⟩ := dense n
    have inc : e n ≤ a n := le_min (low n hn) (le_add_of_nonneg_right (by positivity))
    exact ⟨b, fun l u lo => ok l u (inc.trans_lt lo)⟩
  exact ⟨s n 0, fun l u _ gap _ => by
    obtain ⟨d, ld, du⟩ := exists_between gap
    exact ⟨d, ld, du, rfl⟩⟩

variable {a : ℕ → ℚ} {p : Φ → ℚ} {c : ℚ}

/-- First move toward the common reference and then toward today's
second vector, still before applying the final rounding. -/
def tilt (p : Φ → ℚ) (c : ℚ) (Z : Market Φ ℚ) (a : ℕ → ℚ)
    (P : Market Φ ℚ) (n : ℕ) (j : Φ) : ℚ :=
  a n * Z n j + (1 - a n) * blend p (c/2) P n j

theorem tilt_causal (p : Φ → ℚ) (c : ℚ) (Z : Market Φ ℚ) (a : ℕ → ℚ) :
    Causal (tilt p c Z a) := by
  intro P Q n eq
  funext j
  simp only [tilt, blend, eq n le_rfl]

/-- It suffices to transfer exploits from the tilted market to the
first blend. The left endpoint is the discount forced by the tilt. -/
theorem protects_of_tilt
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval p) (bound : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (top : ∀ n, p (claim n) = 1)
    {Z : Market Φ ℚ} (limits : UnitPrices Z)
    (pos : 0 < c) (le : c ≤ 1) (small : ∀ n, 0 ≤ a n ∧ a n ≤ c / 2)
    {t : ℕ → ℚ → σ} {m : ℕ} (same : ∀ n ≥ m, t n = s n)
    (dense : ∀ n, ∃ b, Signal.DenseAnswer (t n) (a n * (1 - Z n (claim n))) c b)
    (simulation : ∀ f : Policy Φ, ∃ q : Policy Φ, ∀ P,
      ExploitsStream W eval (tilt p c Z a P) (f.toTrader P) →
      ExploitsStream W eval (blend p (c/2) P) (q.toTrader P)) :
    Protects W eval s claim := by
  intro C count
  let r := Set.enumerateCountable count (fun _ => fixedPolicy 0)
  let data : Signal.Inputs σ Φ := ⟨t, claim, r, p, bound, top, Z, limits, c, pos, le⟩
  have joint (n : ℕ) (h : Fin n → Φ → ℚ) :
      ∃ b, Signal.DenseAnswer (Signal.books r n h ∘ t n)
        (a n * (1 - Z n (claim n))) c (Signal.books r n h b) := by
    obtain ⟨b, hit⟩ := dense n
    refine ⟨b, fun l u lo gap hi => ?_⟩
    obtain ⟨d, dl, du, eq⟩ := hit l u lo gap hi
    exact ⟨d, dl, du, congrArg (Signal.books r n h) eq⟩
  let z : Signal.Plan σ Φ := ⟨data, fun n _ => a n, fun {_} _ => (small _).1,
    fun {_} _ => (small _).2, joint⟩
  choose q transfer using fun i => simulation (z.policy i)
  obtain ⟨P, prices, safe⟩ := AdaptiveGraded.exists_market q unit
  let Q := z.view.output P
  refine ⟨Q, z.output_unit prices, ?_⟩
  have cover : C ⊆ Set.range r := Set.subset_range_enumerate count _
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨i, rfl⟩ := cover hf
  have bounded (j) : ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b :=
    ⟨1, fun w hw => (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  have close (n) (late : max m i ≤ n) (w) (hw : w ∈ W.atDay n) :
      |dayProfit Q eval (execute s claim (r i) Q) w n -
        dayProfit (z.before P) eval ((z.policy i).toTrader P) w n| ≤ (1 / 2 : ℚ) ^ n := by
    obtain ⟨after, registered⟩ := max_le_iff.mp late
    rw [dayProfit, execute, ← same n after]
    exact z.error prices registered (unit w (W.anti (Nat.zero_le _) hw))
  obtain ⟨M, _, error⟩ := close_of_tail bounded mesh_cost ⟨max m i, close⟩
  intro exploit
  apply blend_safe (half_pos pos) (by linarith) ref (safe _ ⟨i, rfl⟩)
  apply transfer i P
  exact exploits_of_gap (M := M) exploit
    (fun n w hw => (le_abs_self _).trans (error n w hw))

/-- Neither a surviving world nor eventual settlement is required if a
single reference vector respects every date and prices the observed
claims at one. The opposite vectors may vary freely with time. -/
theorem Windows.exists_market (rich : Windows s)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval p) (bound : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (top : ∀ n, p (claim n) = 1)
    {Z : Market Φ ℚ} (opp : ∀ n, Respects (W.atDay n) eval (Z n))
    (limits : UnitPrices Z) (zero : ∀ n, Z n (claim n) = 0) :
    Protects W eval s claim := by
  obtain ⟨t, m, c, a, same, pos, le, cost, small, dense⟩ := rich.prepare
  apply protects_of_tilt unit ref bound top limits pos le
    (fun n => ⟨(small n).1.le, (small n).2⟩) same
  · simpa only [zero, sub_zero, mul_one] using dense
  have bounded (j) : ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b :=
    ⟨1, fun w hw => (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  exact policy_transfer bounded (tilt_causal p c Z a) cost
    (fun n => (small n).2.trans (by linarith)) (fun _ _ _ => rfl) opp

theorem Windows.protects (rich : Windows s)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    {v : World} (live : v ∈ W.limit) (top : ∀ n, eval v (claim n) = 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0) :
    Protects W eval s claim := by
  choose w hw low using zero
  exact rich.exists_market unit
    (p := eval v) (fun n _ _ lo _ => lo v (Set.mem_iInter.mp live n))
    (unit v (Set.mem_iInter.mp live 0)) top (Z := fun n => eval (w n))
    (fun n _ _ lo _ => lo _ (hw n)) (fun n => unit _ (W.anti (Nat.zero_le _) (hw n))) low

end Rati.LogicalInduction.Universal.Effective.Moving
