/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalReinvestment
import Rati.LogicalInduction.UniversalRadius
import Rati.LogicalInduction.UniversalMarks

/-!
# How much weight can an expert keep overnight?

A fraction `r` of a future quotation can be financed by the old one
if every purchase with a certified floor costs at least `r` times
its new value, measured above that same floor. Cash implies `r ≤ 1`.
The largest such fraction is the reciprocal of the worst overnight
reinvestment factor whenever the latter is finite.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r a b : R}

/-- Finance a fraction of every nonnegative affine payoff at the later quote. -/
def Carries (s : Set World) (eval : World → Φ → R) (p p' : Φ → R) (r : R) : Prop :=
  0 ≤ r ∧ ∀ (q : Portfolio Φ R) (b : R), (∀ w ∈ s, b ≤ value (eval w) q) →
    r * (value p' q - b) ≤ value p q - b

/-- The greatest admissible overnight fraction, which can be zero. -/
def BestCarry (s : Set World) (eval : World → Φ → R) (p p' : Φ → R) (r : R) : Prop :=
  IsGreatest {z | Carries s eval p p' z} r

theorem Carries.le_one (pay : Carries s eval p p' r) : r ≤ 1 := by
  simpa using pay.2 0 (-1) (by simp)

theorem Respects.zero_carries (ok : Respects s eval p) (live : s.Nonempty) (p' : Φ → R) :
    Carries s eval p p' 0 := by
  refine ⟨le_rfl, fun q b low => ?_⟩
  rw [zero_mul]
  exact sub_nonneg.mpr (ok q b low live)

theorem Carries.growth (pay : Carries (W.atDay i) eval (P i) (P (i + 1)) r)
    (risk : UnitRisk W eval P i q) : r * (1 + tick P i q) ≤ 1 := by
  have low (w) (hw : w ∈ W.atDay i) : value (P i) q - 1 ≤ value (eval w) q := by
    have floor := risk w hw
    rw [profit_value] at floor
    linarith
  unfold tick
  have cap := pay.2 _ _ low
  linarith

/-- Nonnegative overnight returns suffice. Lowering the floor by an
arbitrary positive slack handles a portfolio priced at exactly its floor. -/
theorem carries_iff (respect : Respects (W.atDay i) eval (P i))
    (live : (W.atDay i).Nonempty) (nn : 0 ≤ r) :
    Carries (W.atDay i) eval (P i) (P (i + 1)) r ↔
      ∀ q, UnitRisk W eval P i q → 0 ≤ tick P i q → r * (1 + tick P i q) ≤ 1 := by
  refine ⟨fun pay _ risk _ => pay.growth risk, fun tested => ⟨nn, ?_⟩⟩
  have one : r ≤ 1 := by
    simpa using tested 0 (by intro w _; simp) (by simp)
  intro q b low
  by_contra! bad
  let ε := (r * (value (P (i + 1)) q - b) - (value (P i) q - b)) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr bad)
  let d := value (P i) q - b + ε
  have hd : 0 < d := add_pos_of_nonneg_of_pos (sub_nonneg.mpr (respect q b low live)) he
  have risk : UnitRisk W eval P i (d⁻¹ • q) := by
    intro w hw
    rw [portfolioProfit_smul, profit_value, inv_mul_eq_div, le_div_iff₀ hd]
    unfold d
    linarith [low w hw]
  have lim : r * (1 + tick P i (d⁻¹ • q)) ≤ 1 := by
    rcases le_total 0 (tick P i (d⁻¹ • q)) with up | down
    · exact tested _ risk up
    linarith [mul_nonpos_of_nonneg_of_nonpos nn down]
  rw [tick_smul, inv_mul_eq_div, add_div' _ _ _ hd.ne', ← mul_div_assoc,
    div_le_iff₀ hd] at lim
  unfold tick d at lim
  have pos := mul_nonneg nn he.le
  unfold ε at lim pos
  linarith

/-- A comparison of two scalars at every achievable gross return
remains true at the worst case, whether or not it is attained. -/
theorem BestCarry.bound (best : BestCarry (W.atDay i) eval (P i) (P (i + 1)) r)
    (respect : Respects (W.atDay i) eval (P i)) (live : (W.atDay i).Nonempty)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cap : ∀ q, UnitRisk W eval P i q → 0 ≤ tick P i q → a * (1 + tick P i q) ≤ b) :
    a ≤ b * r := by
  rcases hb.eq_or_lt with eq | pos
  · subst b
    simpa using cap 0 (by intro w _; simp) (by simp)
  rw [mul_comm, ← div_le_iff₀ pos]
  refine best.2 ((carries_iff respect live (div_nonneg ha pos.le)).mpr ?_)
  intro q risk up
  rw [div_mul_eq_mul_div, div_le_iff₀ pos, one_mul]
  exact cap q risk up

/-- A greatest fraction exists over complete ordered fields, even for
infinite languages. This is a one-step construction. -/
theorem bestCarry_exists (lub : HasSuprema R) (respect : Respects (W.atDay i) eval (P i))
    (live : (W.atDay i).Nonempty) :
    ∃ r : R, BestCarry (W.atDay i) eval (P i) (P (i + 1)) r := by
  let S := {r | Carries (W.atDay i) eval (P i) (P (i + 1)) r}
  have zero : 0 ∈ S := respect.zero_carries live _
  obtain ⟨r, high, least⟩ := lub S ⟨0, zero⟩ ⟨1, fun _ h => Carries.le_one h⟩
  refine ⟨r, (carries_iff respect live (high zero)).mpr ?_, high⟩
  intro q risk up
  have pos := add_pos_of_pos_of_nonneg zero_lt_one up
  rw [← le_div_iff₀ pos]
  exact least (fun _ h => (le_div_iff₀ pos).mpr (Carries.growth h risk))

end Rati.LogicalInduction.Universal
