/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpread
import Rati.LogicalInduction.EffectiveMovingGateStep

/-!
# Continuous rounding on finitely many signal values

If no single signal value occurs densely on any interval, every finite
selection of values can be avoided on a smaller open interval. Place one
continuous transition inside such a gap in each mesh cell. The resulting
feature approximates the price everywhere and gives exact grid points
whenever the signal belongs to the selection.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

variable {σ Φ : Type*} {f : ℚ → σ}

/-- One answer occurs densely in a nonempty interval of unit prices. -/
def Somewhere (f : ℚ → σ) : Prop :=
  ∃ l u : ℚ, 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ ∃ b, Signal.DenseAnswer f l u b

/-- Thinness of each individual answer leaves gaps even after finitely
many answers are pooled. -/
theorem gap (thin : ¬ Somewhere f) (S : Set σ) (finite : S.Finite) {a b : ℚ}
    (lo : 0 ≤ a) (lt : a < b) (hi : b ≤ 1) :
    ∃ l u : ℚ, a < l ∧ l < u ∧ u < b ∧ ∀ d, l < d → d < u → f d ∉ S := by
  induction S, finite using Set.Finite.induction_on with
  | empty =>
    obtain ⟨l, al, lb⟩ := exists_between lt
    obtain ⟨u, lu, ub⟩ := exists_between lb
    exact ⟨l, u, al, lu, ub, fun _ _ _ => Set.notMem_empty _⟩
  | @insert v S _ _ ih =>
    obtain ⟨l, u, al, lu, ub, miss⟩ := ih
    have no : ¬ Signal.DenseAnswer f l u v :=
      fun yes => thin ⟨l, u, lo.trans al.le, lu, ub.le.trans hi, v, yes⟩
    unfold Signal.DenseAnswer at no
    push Not at no
    obtain ⟨x, y, lx, xy, yu, avoid⟩ := no
    refine ⟨x, y, al.trans lx, xy, yu.trans ub, fun d xd dy mem => ?_⟩
    exact (Set.mem_insert_iff.mp mem).elim (avoid d xd dy) (miss d (lx.trans xd) (dy.trans yu))

theorem somewhere_of_finite (finite : (Set.range f).Finite) : Somewhere f := by
  by_contra thin
  obtain ⟨l, u, _, lu, _, avoid⟩ := gap thin _ finite le_rfl zero_lt_one le_rfl
  obtain ⟨d, ld, du⟩ := exists_between lu
  exact avoid d ld du (Set.mem_range_self d)

/-- At this one resolution, every cell has a gap missing all selected prices. -/
def MeshGaps (D : Set ℚ) (δ : ℚ) (k : ℕ) : Prop :=
  ∀ i < k, ∃ l u : ℚ, i * δ < l ∧ l < u ∧ u < ↑(i + 1) * δ ∧
    ∀ d, l < d → d < u → d ∉ D

theorem mesh_cell {N : ℕ} (pos : 0 < N) {i : ℕ} (lt : i < N) :
    let δ := 1 / (N : ℚ)
    0 ≤ i * δ ∧ i * δ < ↑(i + 1) * δ ∧ ↑(i + 1) * δ ≤ 1 := by
  have np : (0 : ℚ) < N := by exact_mod_cast pos
  intro δ
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨by positivity, mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) dp, ?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr lt) dp.le).trans_eq
    (mul_div_cancel₀ _ np.ne')

theorem mesh_gaps (thin : ¬ Somewhere f) (S : Set σ) (finite : S.Finite)
    {N : ℕ} (pos : 0 < N) : MeshGaps (f ⁻¹' S) (1 / N) N := by
  intro i lt
  obtain ⟨lo, inc, hi⟩ := mesh_cell pos lt
  exact gap thin S finite lo inc hi

/-- After the first `k` steps the approximation is exact at the upper
endpoint and remains constant above it. This keeps errors from accumulating. -/
private theorem staircase {D : Set ℚ} (n : ℕ) (j : Φ) {δ : ℚ} (pos : 0 < δ)
    (k : ℕ) (holes : MeshGaps D δ k) :
    ∃ e : ExpressibleFeature Φ ℚ, e.rank ≤ n ∧ ∀ P : Market Φ ℚ, 0 ≤ P n j →
      (k * δ ≤ P n j → e.eval P = k * δ) ∧
      (P n j ≤ k * δ → |e.eval P - P n j| ≤ δ) ∧
      (P n j ∈ D → ∃ i : ℕ, i ≤ k ∧ e.eval P = i * δ) := by
  induction k with
  | zero =>
    refine ⟨.const 0, Nat.zero_le _, fun P nn => ⟨fun _ => by simp [ExpressibleFeature.eval],
      fun le => ?_, fun _ => ⟨0, le_rfl, by simp [ExpressibleFeature.eval]⟩⟩⟩
    have eq : P n j = 0 := le_antisymm (by simpa using le) nn
    simpa [ExpressibleFeature.eval, eq] using pos.le
  | succ k ih =>
    have step : (↑(k + 1) : ℚ) * δ = k * δ + δ := by simp [add_mul]
    have inc : (k : ℚ) * δ < ↑(k + 1) * δ := by
      rw [step]
      exact lt_add_of_pos_right _ pos
    obtain ⟨e, rank, spec⟩ := ih (fun i hi => holes i (Nat.lt_succ_of_lt hi))
    obtain ⟨l, u, kl, lu, uk, avoid⟩ := holes k (Nat.lt_succ_self k)
    let gate : ExpressibleFeature Φ ℚ :=
      .ctsIndGtFeature (u - l) (.price n j) (.const l)
    have small : gate.rank ≤ n := by
      simp [gate, ExpressibleFeature.rank_ctsIndGtFeature, ExpressibleFeature.rank]
    refine ⟨.add e (.mul (.const δ) gate), max_le rank (max_le (Nat.zero_le _) small), ?_⟩
    intro P nn
    obtain ⟨above, close, discrete⟩ := spec P nn
    let r := ctsIndGt (u - l) (P n j) l
    have off (le : P n j ≤ l) : r = 0 := ctsIndGt_eq_zero_of_le (sub_pos.mpr lu) le
    have on (le : u ≤ P n j) : r = 1 :=
      ctsIndGt_eq_one_of_ge (sub_pos.mpr lu) (by rwa [add_sub_cancel])
    have val : gate.eval P = r := by
      simp [gate, r, ExpressibleFeature.eval]
    simp only [ExpressibleFeature.eval, val]
    refine ⟨fun le => ?_, fun le => ?_, fun mem => ?_⟩
    · rw [above (inc.le.trans le), on (uk.le.trans le), mul_one, step]
    · rcases le_total (P n j) (k * δ) with left | right
      · rw [off (left.trans kl.le), mul_zero, add_zero]
        exact close left
      rw [above right, abs_le]
      have low : 0 ≤ δ * r := mul_nonneg pos.le (ctsIndGt_nonneg ..)
      have high : δ * r ≤ δ := mul_le_of_le_one_right pos.le (ctsIndGt_le_one ..)
      constructor <;> linarith only [low, high, step, right, le]
    · obtain ⟨i, ik, eq⟩ := discrete mem
      rcases le_or_gt (P n j) l with left | right
      · exact ⟨i, Nat.le_succ_of_le ik, by rw [off left, mul_zero, add_zero, eq]⟩
      have ge : u ≤ P n j := le_of_not_gt fun lt => avoid _ right lt mem
      exact ⟨i + 1, Nat.succ_le_succ ik, by simp [on ge, eq, add_mul]⟩

/-- The grid is exact on the selected prices even if gaps were only found
at this particular resolution. -/
theorem MeshGaps.steps {D : Set ℚ} {N : ℕ} (holes : MeshGaps D (1 / N) N)
    (pos : 0 < N) (n : ℕ) (j : Φ) :
    ∃ e : ExpressibleFeature Φ ℚ, e.rank ≤ n ∧ ∀ P : Market Φ ℚ, Reader.UnitPrices P →
      |e.eval P - P n j| ≤ 1 / N ∧
      (P n j ∈ D → ∃ i : Fin (N + 1), e.eval P = (i.val : ℚ) * (1 / N)) := by
  have np : (0 : ℚ) < N := by exact_mod_cast pos
  have top : (N : ℚ) * (1 / N) = 1 := mul_div_cancel₀ _ np.ne'
  obtain ⟨e, rank, spec⟩ := staircase n j (by positivity) N holes
  refine ⟨e, rank, fun P unit => ?_⟩
  obtain ⟨_, close, discrete⟩ := spec P (unit n j).1
  refine ⟨close ((unit n j).2.trans_eq top.symm), fun mem => ?_⟩
  obtain ⟨i, le, eq⟩ := discrete mem
  exact ⟨⟨i, Nat.lt_succ_of_le le⟩, eq⟩

/-- An approximation of rank at most `n` to the current coordinate whose range
on the selected answers has at most `N + 1` possible prices. -/
theorem grid_steps (thin : ¬ Somewhere f) (S : Set σ) (finite : S.Finite)
    (N : ℕ) (pos : 0 < N) (n : ℕ) (j : Φ) :
    ∃ e : ExpressibleFeature Φ ℚ, e.rank ≤ n ∧ ∀ P : Market Φ ℚ, Reader.UnitPrices P →
      |e.eval P - P n j| ≤ 1 / N ∧
      (f (P n j) ∈ S → ∃ i : Fin (N + 1), e.eval P = (i.val : ℚ) * (1 / N)) :=
  (mesh_gaps thin S finite pos).steps pos n j

theorem resolution {ε : ℚ} (pos : 0 < ε) : ∃ N : ℕ, 0 < N ∧ 1 / (N : ℚ) ≤ ε := by
  obtain ⟨N, big⟩ := exists_nat_gt (1 / ε)
  have np : (0 : ℚ) < N := lt_trans (by positivity) big
  have small : 1 / (N : ℚ) < ε := by
    rw [div_lt_iff₀ np, mul_comm]
    exact (div_lt_iff₀ pos).mp big
  exact ⟨N, by exact_mod_cast np, small.le⟩

theorem MeshGaps.grid {D : Set ℚ} {N : ℕ} (holes : MeshGaps D (1 / N) N)
    (pos : 0 < N) {ε : ℚ} (small : 1 / (N : ℚ) ≤ ε) (n : ℕ) (j : Φ) :
    ∃ (e : ExpressibleFeature Φ ℚ) (A : Set ℚ), e.rank ≤ n ∧ A.Finite ∧
      ∀ P : Market Φ ℚ, Reader.UnitPrices P → |e.eval P - P n j| ≤ ε ∧
        (P n j ∈ D → e.eval P ∈ A) := by
  obtain ⟨e, rank, ok⟩ := holes.steps pos n j
  let point (i : Fin (N + 1)) := (i.val : ℚ) * (1 / N)
  refine ⟨e, Set.range point, rank, Set.finite_range _, fun P unit => ?_⟩
  obtain ⟨close, exactOn⟩ := ok P unit
  refine ⟨close.trans small, fun mem => ?_⟩
  obtain ⟨i, eq⟩ := exactOn mem
  exact ⟨i, eq.symm⟩

theorem grid (thin : ¬ Somewhere f) (S : Set σ) (finite : S.Finite)
    {ε : ℚ} (pos : 0 < ε) (n : ℕ) (j : Φ) :
    ∃ (e : ExpressibleFeature Φ ℚ) (A : Set ℚ), e.rank ≤ n ∧ A.Finite ∧
      ∀ P : Market Φ ℚ, Reader.UnitPrices P → |e.eval P - P n j| ≤ ε ∧
        (f (P n j) ∈ S → e.eval P ∈ A) := by
  obtain ⟨N, np, small⟩ := resolution pos
  exact (mesh_gaps thin S finite np).grid np small n j

end Rati.LogicalInduction.Universal.Effective.Spread
