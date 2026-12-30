/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMoving
import Rati.LogicalInduction.EffectiveSignalGate

/-!
# Daily gaps in a moving signal

For a fixed sale count, look for the first multiple of the day's
dyadic mesh above which one answer is dense. Stepping back one mesh
gives a guaranteed purchase gain. It can be zero, in which case the
trader can skip that date.

Failure of `Windows` forces unbounded cumulative gains at every fixed
sale count. These daily lower bounds decrease with the sale count, so
a single sequence controls all stages before any fixed target.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving.Gate

open Diagonal Finset

variable {σ : Type*} {s : ℕ → ℚ → σ}

theorem limit_unit (k : ℕ) : 0 < Signal.limit k ∧ Signal.limit k ≤ 1 := by
  unfold Signal.limit
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have bound : (1 / 2 : ℚ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith [Nat.cast_nonneg (α := ℚ) k]

theorem limit_anti : Antitone Signal.limit := by
  intro j k h
  unfold Signal.limit
  exact div_le_div₀ (by positivity)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ h))
    (by positivity) (add_le_add_left (by exact_mod_cast h) _)

def mesh (n : ℕ) : ℚ := (1 / 2 : ℚ) ^ n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_sum (n : ℕ) : (∑ i ∈ range n, mesh i) + 2 * mesh n = 2 := by
  induction n with
  | zero => norm_num [mesh]
  | succ n ih =>
    rw [sum_range_succ, show mesh (n + 1) = mesh n * (1 / 2) from pow_succ _ n]
    linarith only [ih]

variable (s)

def DenseFrom (k n j : ℕ) : Prop :=
  ∃ b, Signal.DenseAnswer (s n) (j * mesh n) (Signal.limit k) b

/-- Starting at or beyond the right endpoint makes the test vacuous. -/
theorem beyond (k n j : ℕ) (h : Signal.limit k ≤ j * mesh n) : DenseFrom s k n j := by
  refine ⟨s n 0, fun l u lo width hi => ?_⟩
  exact ((lo.trans (width.trans hi)).not_ge h).elim

theorem exists_dense (k n : ℕ) : ∃ j, DenseFrom s k n j := by
  obtain ⟨j, large⟩ := exists_nat_gt (Signal.limit k / mesh n)
  exact ⟨j, beyond s k n j ((div_lt_iff₀ (mesh_pos n)).mp large).le⟩

open Classical in
noncomputable def index (k n : ℕ) : ℕ := Nat.find (exists_dense s k n)

theorem index_spec (k n : ℕ) : DenseFrom s k n (index s k n) := by
  classical
  exact Nat.find_spec (exists_dense s k n)

theorem index_min {k n j : ℕ} (h : DenseFrom s k n j) : index s k n ≤ j := by
  classical
  exact Nat.find_min' (exists_dense s k n) h

/-- A dense answer remains dense when the right endpoint decreases. -/
theorem index_anti (n : ℕ) {j k : ℕ} (le : j ≤ k) : index s k n ≤ index s j n := by
  obtain ⟨b, dense⟩ := index_spec s j n
  exact index_min s ⟨b, fun l u lo width hi => dense l u lo width (hi.trans_le (limit_anti le))⟩

/-- Price level immediately before the first successful mesh point.
At index zero the lower bound is also zero. -/
noncomputable def floor (k n : ℕ) : ℚ := ↑(index s k n - 1) * mesh n

theorem floor_nn (k n : ℕ) : 0 ≤ floor s k n :=
  mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le

theorem floor_anti (n : ℕ) {j k : ℕ} (le : j ≤ k) : floor s k n ≤ floor s j n :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right (index_anti s n le) 1))
    (mesh_pos n).le

theorem blocked {k n : ℕ} (pos : 0 < floor s k n) :
    ¬ DenseFrom s k n (index s k n - 1) := by
  intro dense
  have le := index_min s dense
  have z : index s k n = 0 := by omega
  simp [floor, z] at pos

theorem floor_limit (k n : ℕ) : floor s k n ≤ Signal.limit k := by
  by_contra! big
  exact blocked s ((limit_unit k).1.trans big) (beyond s _ _ _ big.le)

/-- The mesh search chooses a dense interval within one mesh of the floor. -/
theorem index_le (k n : ℕ) : (index s k n : ℚ) * mesh n ≤ floor s k n + mesh n := by
  have le : (index s k n : ℚ) ≤ ↑(index s k n - 1) + 1 := by
    exact_mod_cast (by omega : index s k n ≤ index s k n - 1 + 1)
  simpa [floor, add_mul] using mul_le_mul_of_nonneg_right le (mesh_pos n).le

/-- A bounded total of daily floors would leave a window after charging
an additional two units for all rounding errors. -/
theorem windows_of_finite (k : ℕ) (cost : FiniteCost (floor s k)) : Windows s := by
  obtain ⟨B, bound⟩ := cost.2
  refine ⟨Signal.limit k, (limit_unit k).1, (limit_unit k).2,
    fun n => (index s k n : ℚ) * mesh n, ⟨fun n => mul_nonneg (Nat.cast_nonneg _)
      (mesh_pos n).le, B + 2, fun n => ?_⟩, index_spec s k⟩
  refine (sum_le_sum (fun i _ => index_le s k i)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (bound n) (by linarith only [mesh_sum n, mesh_pos n])

variable {s}

/-- For each stage a finite prefix of the floors covers any target. -/
theorem large_sum (lack : ¬ Windows s) (k : ℕ) (H : ℚ) :
    ∃ N, H ≤ ∑ n ∈ range N, floor s k n := by
  by_contra! small
  exact lack (windows_of_finite s k ⟨floor_nn s k, H, fun n => (small n).le⟩)

/-- At a positive floor no single answer is dense on the remaining
interval. Choose a gap separately for each possible answer. -/
theorem gaps {k n : ℕ} (pos : 0 < floor s k n) :
    ∃ g : Signal.Gap (s n) k, g.floor = floor s k n := by
  have no := blocked s pos
  unfold DenseFrom Signal.DenseAnswer at no
  push Not at no
  choose l u h using no
  refine ⟨⟨floor s k n, l, u, pos, fun b => (h b).1, fun b => (h b).2.1,
    fun b => (h b).2.2.1, fun d lower => ?_⟩, rfl⟩
  exact le_of_not_gt fun upper => (h _).2.2.2 d lower upper rfl

/-- At a given stage and day, the quantity is implemented by a rank-bounded
feature for each signal answer. The gain bounds apply to every rational
discount, including those outside the unit interval. -/
structure Step (s : ℕ → ℚ → σ) (k n : ℕ) where
  order : ℚ → ℚ
  feature : σ → ExpressibleFeature ℕ ℚ
  rank : ∀ b, (feature b).rank ≤ n
  eval : ∀ P, (feature (s n (discount P n))).eval P = order (discount P n)
  sell : ∀ d, order d < 0 →
    order d = -((k : ℚ) + 1) ∧ -((1 / 2 : ℚ) ^ (k + 1)) ≤ order d * d
  buy : ∀ d, 0 ≤ order d → order d ≤ 1 ∧ floor s k n ≤ order d * d

/-- Skip zero-floor days. Otherwise the order changes continuously from
selling to buying inside the missing interval. -/
theorem step_exists (s : ℕ → ℚ → σ) (k n : ℕ) : Nonempty (Step s k n) := by
  rcases (floor_nn s k n).eq_or_lt with zero | pos
  · exact ⟨⟨fun _ => 0, fun _ => .const 0, fun _ => Nat.zero_le _, fun _ => rfl,
      fun _ h => (lt_irrefl _ h).elim, fun d _ => ⟨zero_le_one, by rw [← zero, zero_mul]⟩⟩⟩
  obtain ⟨g, eq⟩ := gaps pos
  let order (d : ℚ) := if d ≤ g.left (s n d) then -((k : ℚ) + 1) else 1
  refine ⟨⟨order, fun b => g.feature b n, fun b => g.feature_rank b n, fun P => ?_,
    fun d neg => ?_, fun d nn => ?_⟩⟩
  · let d := discount P n
    let b := s n d
    have width := sub_pos.mpr (g.width b)
    simp only [Signal.Gap.feature, ExpressibleFeature.eval, ExpressibleFeature.eval_ctsIndGtFeature,
      ExpressibleFeature.eval_sub]
    change -((k : ℚ) + 1) + ((k : ℚ) + 2) * ctsIndGt (g.right b - g.left b) d (g.left b) =
      if d ≤ g.left b then -((k : ℚ) + 1) else 1
    split
    · next sale => rw [ctsIndGt_eq_zero_of_le width sale, mul_zero, add_zero]
    · next buy =>
      have upper : g.right b ≤ d := g.gap d (lt_of_not_ge buy)
      rw [ctsIndGt_eq_one_of_ge width (by linarith)]
      ring
  · unfold order at neg ⊢
    split
    · next small =>
      have cap := small.trans (g.left_lt_limit _).le
      have cost := (le_div_iff₀ (by positivity : 0 < (k : ℚ) + 1)).mp cap
      exact ⟨rfl, by linarith only [cost]⟩
    · next large => rw [ite_eq_right large] at neg; norm_num at neg
  · unfold order at nn ⊢
    split
    · next small =>
      rw [ite_eq_left small] at nn
      linarith [Nat.cast_nonneg (α := ℚ) k]
    · next large =>
      rw [one_mul, ← eq]
      exact ⟨le_rfl, ((g.lower _).trans (lt_of_not_ge large)).le⟩

end Rati.LogicalInduction.Universal.Effective.Moving.Gate
