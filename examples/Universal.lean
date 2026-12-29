/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCompleteness
import Rati.LogicalInduction.BooleanFrontierInfinite

/-!
# Four small tests of unrestricted safety

All examples have one claim. Geometric contraction toward an endpoint
admits an optimal quote every day but no safe path. One transition to
that endpoint gives a bounded market but defeats packing from day zero.
An unbounded initial opportunity is fatal, while a missing rational cut
may require price movement even in the absence of any surviving world.
-/

namespace UniversalExamples

open Rati.LogicalInduction Universal Universal.Interval

namespace Shrink

def r (i : ℕ) : ℚ := (1/2 : ℚ)^i

def evidence : WorldStream ℚ where
  atDay n := Set.Icc 0 (r n)
  anti := by
    apply antitone_nat_of_succ_le
    intro i w h
    refine ⟨h.1, h.2.trans ?_⟩
    exact pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1/2) (by norm_num) (Nat.le_succ i)

theorem survives : 0 ∈ evidence.limit :=
  Set.mem_iInter.mpr fun i => ⟨le_rfl, by unfold r; positivity⟩

theorem centered (i : ℕ) :
    Centered (evidence.atDay i) payoff (payoff (r i/2)) 1 := by
  have eq : evidence.atDay i = band (r i/2) (r i/2) := by
    ext w
    change 0 ≤ w ∧ w ≤ r i ↔ |w - r i/2| ≤ r i/2
    rw [abs_le]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [eq]
  exact mid _ _

/-- Two tickets defeat any proposed factor on any tail. -/
theorem fails (m : ℕ) {D : ℚ} (pos : 0 < D) : ¬ Balanced evidence payoff m D := by
  intro test
  have hp (i) : 0 < r i := by unfold r; positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr pos)
    (by norm_num : (1/2 : ℚ) < 1)
  have small : r (m+k) < r m / D := by
    rw [div_eq_mul_one_div]
    unfold r
    rw [pow_add]
    exact mul_lt_mul_of_pos_left hk (hp m)
  let q : Portfolio Unit ℚ := Finsupp.single () 1
  let buy : Ticket evidence payoff m :=
    ⟨m, le_rfl, q, 0, fun w h => by simpa [q, payoff] using h.1,
      r m, ⟨(hp m).le, le_rfl⟩⟩
  let sell : Ticket evidence payoff m :=
    ⟨m+k, Nat.le_add_right .., -q, -r (m+k), fun w h => by simpa [q, payoff] using h.2,
      0, ⟨le_rfl, (hp _).le⟩⟩
  have cap := test [buy, sell] (by simp [buy, sell])
  simp [buy, sell, Ticket.demand, q, payoff] at cap
  linarith [div_pos (hp (m+k)) pos]

theorem no_market (P : Market Unit ℚ) :
    ¬ IsLogicalInductorStream evidence payoff Set.univ P := by
  intro safe
  obtain ⟨m, _, one, test⟩ := packing_of_li safe
  exact fails m (zero_lt_one.trans_le one) test

end Shrink

namespace Release

/-- The right endpoint becomes certain after the first trade. -/
def evidence : WorldStream ℚ where
  atDay n := if n = 0 then Set.Icc 0 1 else {1}
  anti := by
    apply antitone_nat_of_succ_le
    rintro n w hw
    simp at hw
    subst w
    split <;> simp

def price : Market Unit ℚ := fun n _ => if n = 0 then 1/2 else 1

theorem capped : WealthAt evidence payoff price 0 1 := by
  intro T _ n risk w hw
  have h : 0 ≤ w ∧ w ≤ 1 := evidence.anti (Nat.zero_le n) hw
  have live : 1-w ∈ evidence.atDay 0 := by
    change 0 ≤ 1-w ∧ 1-w ≤ 1
    constructor <;> linarith [h.1, h.2]
  have low := risk 0 (Nat.zero_le _) _ live
  have free (j) (hj : j ∈ Finset.range n) : dayProfit price payoff T w (j+1) = 0 := by
    have later := evidence.anti (show j+1 ≤ n from Finset.mem_range.mp hj) hw
    simp [evidence] at later
    simp [dayProfit, profit_value, scalar_value, payoff, price, later]
  rw [worldProfit, Finset.sum_range_succ', Finset.sum_eq_zero free, zero_add]
  simp [worldProfit, dayProfit, profit_value, scalar_value, payoff, price] at low ⊢
  linarith

/-- The cap starts at zero, yet a common quote for both dates is
impossible for every finite factor. -/
theorem fails {D : ℚ} (pos : 0 < D) : ¬ Balanced evidence payoff 0 D := by
  intro test
  let q : Portfolio Unit ℚ := Finsupp.single () 1
  let sell : Ticket evidence payoff 0 :=
    ⟨0, le_rfl, -q, -1, fun w h => by simpa [q, payoff] using h.2,
      0, ⟨le_rfl, zero_le_one⟩⟩
  let buy : Ticket evidence payoff 0 :=
    ⟨1, by omega, q, 1, fun w h => by simp [evidence] at h; simp [q, payoff, h],
      1, by simp [evidence]⟩
  have cap := test [buy, sell] (by simp [buy, sell])
  simp [buy, sell, Ticket.demand, q, payoff] at cap
  linarith [one_div_pos.mpr pos]

end Release


namespace Early

def evidence : WorldStream ℚ where
  atDay n := if n = 0 then Set.Ici 0 else {0}
  anti := by
    apply antitone_nat_of_succ_le
    rintro n w hw
    simp at hw
    subst w
    split <;> simp

theorem no_market (P : Market Unit ℚ) :
    ¬ IsLogicalInductorStream evidence payoff Set.univ P := by
  intro safe
  let q : Portfolio Unit ℚ := Finsupp.single () 1
  obtain ⟨B, cap⟩ := (unrestricted_iff.mp safe).1 0 q trivial 0
    (fun w h => by simpa [q, payoff] using (show 0 ≤ w from h))
  have bound := cap (|B|+1) (show 0 ≤ |B|+1 by positivity)
  simp only [q, payoff, value_single, one_mul] at bound
  linarith [le_abs_self B]

end Early

/-- Follow a missing cut in the rational field. -/
theorem no_constant :
    ∃ a : Bands ℚ, a.worlds.limit = ∅ ∧
      IsLogicalInductorStream a.worlds payoff Set.univ a.market ∧
      ∀ p, ¬ IsLogicalInductorStream a.worlds payoff Set.univ (fun _ => p) := by
  apply moving_only _ _ BooleanFrontier.OpenCut.no_lub
  · exact ⟨0, by norm_num [BooleanFrontier.OpenCut.worlds]⟩
  refine ⟨2, fun w hw => ?_⟩
  nlinarith [hw.2, sq_nonneg (w - 1)]

end UniversalExamples
