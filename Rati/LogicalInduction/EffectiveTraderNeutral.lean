/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderUniform
import Rati.LogicalInduction.EffectiveTraderReserve

/-!
# Neutral discounts for regular trading rules

If short increases in the discount cause only small increases in the
order, a finite mesh finds a discount with arbitrarily small gains on
both settlements. A single market can keep the rule below any target
above its opening balance forever. Solvency plays no role in this bound.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

variable {f : Rule} {s : List ℚ} {b H ε : ℚ} {N : ℕ}

/-- A uniform bound on upward changes at each fixed past. Downward
jumps are unrestricted. -/
def UpperModulus (f : Rule) : Prop :=
  ∀ s, Valid s → ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧
    ∀ d e : ℚ, 0 ≤ d → d ≤ e → e ≤ 1 → e ≤ d + δ → f s e ≤ f s d + ε

theorem Regular.upperModulus (reg : Regular f) : UpperModulus f := by
  intro s valid ε pos
  obtain ⟨δ, dp, cap⟩ := reg s valid ε pos
  refine ⟨δ, dp, fun d e nd de ue near => ?_⟩
  have diff : |e - d| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr de)]
    linarith only [near]
  exact sub_le_iff_le_add'.mp (abs_le.mp (cap e (nd.trans de) ue d nd (de.trans ue) diff)).2

/-- Either an endpoint works or a mesh from right to left finds a
nonnegative order just above a negative one. -/
theorem UpperModulus.neutral (reg : UpperModulus f) (valid : Valid s) (pos : 0 < ε) :
    ∃ d : ℚ, 0 ≤ d ∧ d ≤ 1 ∧ f s d * d ≤ ε ∧ f s d * (d - 1) ≤ ε := by
  by_cases start : 0 ≤ f s 0
  · exact ⟨0, le_rfl, zero_le_one, by simpa using pos.le, by linarith⟩
  by_cases last : f s 1 ≤ 0
  · exact ⟨1, zero_le_one, le_rfl, by simpa using last.trans pos.le, by simpa using pos.le⟩
  obtain ⟨δ, dp, near⟩ := reg s valid ε pos
  obtain ⟨m, wide⟩ := Archimedean.arch (1 : ℚ) dp
  rw [nsmul_eq_mul] at wide
  have scan (i : ℕ) (e : ℚ) (ne : 0 ≤ e) (eu : e ≤ 1) (span : e ≤ i * δ) (up : 0 ≤ f s e) :
      ∃ d : ℚ, 0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ f s d ∧ f s d ≤ ε := by
    induction i generalizing e with
    | zero =>
      have eq : e = 0 := le_antisymm (by simpa using span) ne
      exact (start (eq ▸ up)).elim
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at span
      let d := max 0 (e - δ)
      have nd : 0 ≤ d := le_max_left _ _
      have de : d ≤ e := max_le ne (sub_le_self _ dp.le)
      have short : d ≤ i * δ := max_le (by positivity) (by linarith only [span])
      by_cases good : 0 ≤ f s d
      · exact ih d nd (de.trans eu) short good
      have close : e ≤ d + δ := sub_le_iff_le_add.mp (le_max_right _ _)
      have step := near d e nd de eu close
      exact ⟨e, ne, eu, up, by linarith only [step, lt_of_not_ge good]⟩
  obtain ⟨d, nd, du, up, tiny⟩ := scan m 1 zero_le_one le_rfl wide (le_of_not_ge last)
  exact ⟨d, nd, du, (mul_le_of_le_one_right up du).trans tiny,
    (mul_nonpos_of_nonneg_of_nonpos up (sub_nonpos.mpr du)).trans pos.le⟩

/-- Spend at most half the remaining distance to the target. -/
theorem UpperModulus.extend (reg : UpperModulus f) (valid : Valid s) (low : Below b f H s) :
    ∃ d, Valid (d :: s) ∧ Below b f H (d :: s) := by
  have small : capital b f s < H := by
    cases s with
    | nil => exact low
    | cons d s => rw [Below] at low; exact low.2.1
  obtain ⟨d, nd, ud, a, z⟩ := reg.neutral valid (half_pos (sub_pos.mpr small))
  refine ⟨d, valid_cons valid nd ud, ?_⟩
  rw [Below, branch, capital]
  exact ⟨low, by linarith only [small, a], by linarith only [small, z]⟩

/-- A single market keeps all settlements below the target at every horizon. -/
theorem UpperModulus.market (reg : UpperModulus f) (gap : b < H) :
    ∃ P : Market ℕ ℚ, (∀ n, 0 ≤ P n n ∧ P n n ≤ 1) ∧
      ∀ n, Below b f H (history P n) := by
  let X := {s : List ℚ // Valid s ∧ Below b f H s}
  let start : X := ⟨[], by simp [Valid], gap⟩
  choose d step using fun s : X => reg.extend s.property.1 s.property.2
  let nextState (s : X) : X := ⟨d s :: s.val, step s⟩
  let state : ℕ → X := Nat.rec start fun _ => nextState
  let P : Market ℕ ℚ := fun n _ => 1 - d (state n)
  have actual (n : ℕ) : history P n = (state n).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [history, ih, discount]
      simp only [P, sub_sub_cancel]
      rfl
  refine ⟨P, fun n => ?_, fun n => by rw [actual]; exact (state n).property.2⟩
  have unit := (step (state n)).1 _ List.mem_cons_self
  exact ⟨sub_nonneg.mpr unit.2, sub_le_self _ unit.1⟩

/-- Even with unlimited downside, only targets met at the opening can be forced. -/
theorem UpperModulus.forces_iff (reg : UpperModulus f) : Forces b f H N ↔ H ≤ b := by
  constructor
  · intro hit
    by_contra! gt
    obtain ⟨P, unit, low⟩ := reg.market gt
    exact hit _ (history_valid unit N) (history_length P N) (low N)
  exact fun le => forces_iff_or.mpr (.inl le)

theorem Regular.forces_iff (reg : Regular f) : Forces b f H N ↔ H ≤ b :=
  reg.upperModulus.forces_iff

/-- At any finite deadline, the sharp target for regular rules is the
opening balance. The rule placing no orders attains it. -/
theorem regular_horizon_iff :
    (∃ f : Rule, Regular f ∧ Solvent 1 f ∧ Forces 1 f H N) ↔ H ≤ 1 := by
  constructor
  · rintro ⟨f, reg, _, hit⟩
    exact reg.forces_iff.mp hit
  intro le
  have reg : Regular 0 := by
    intro s _ ε pos
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ => by simpa using pos.le⟩
  have cash (s : List ℚ) : capital 1 0 s = 1 := by
    induction s <;> simp [capital, *]
  exact ⟨0, reg, ⟨zero_le_one, fun s _ d _ _ => by simp [branch, cash]⟩,
    reg.forces_iff.mpr le⟩

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
