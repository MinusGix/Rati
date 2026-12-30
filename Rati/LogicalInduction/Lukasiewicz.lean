/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Propositional
import Rati.LogicalInduction.GradedClaims
import Rati.LogicalInduction.OpenFrontier

/-!
# A graded stream with no finite projection

The first n atoms have degree one half on day n. The next one can take
every rational value in the unit interval. The graded existence theorem
still gives one market that learns the value of each fixed atom.
-/

namespace Rati.LogicalInduction.GradedClaims.Lukasiewicz

open Existence Complete

/-- Rational Łukasiewicz propositional semantics. -/
abbrev Formula := PropExpr ℕ Unit

def Formula.imp (a b : Formula) : Formula := .binary () a b

abbrev Degree := Set.Icc (0 : ℚ) 1
abbrev Assignment := ℕ → Degree

def value (v : Assignment) : Formula → ℚ :=
  PropExpr.fold (fun i => (v i).val) (1 - ·) (fun _ a b => min 1 (1 - a + b))

theorem unit (v : Assignment) (a : Formula) : 0 ≤ value v a ∧ value v a ≤ 1 := by
  refine PropExpr.invariant _ _ _ (fun d => 0 ≤ d ∧ d ≤ 1)
    (fun i => (v i).property) ?_ ?_ a
  · intro x h
    constructor <;> linarith [h.1, h.2]
  · intro _ x y hx hy
    exact ⟨le_min zero_le_one (by linarith [hx.2, hy.1]), min_le_left ..⟩

/-- At day n the first n atoms are each equivalent to their own negations. -/
def stream : WorldStream Assignment where
  atDay n := {v | ∀ i < n, (v i).val = 1 / 2}
  anti _ _ h _ hv i hi := hv i (lt_of_lt_of_le hi h)

theorem meaning (v : Assignment) (i : ℕ) :
    (value v (.imp (.atom i) (.neg (.atom i))) = 1 ∧
     value v (.imp (.neg (.atom i)) (.atom i)) = 1) ↔ (v i).val = 1 / 2 := by
  simp only [value, Formula.imp, PropExpr.fold, min_eq_left_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    linarith
  · intro h
    constructor <;> linarith

def half : Degree := ⟨1 / 2, by constructor <;> norm_num⟩

theorem survives : stream.limit.Nonempty := by
  refine ⟨fun _ => half, Set.mem_iInter.mpr ?_⟩
  exact fun _ _ _ => rfl

/-- On every day the next atom still has all rational degrees as possible values. -/
theorem fresh_range (n : ℕ) :
    Set.Icc (0 : ℚ) 1 ⊆ (fun w => value w (.atom n)) '' stream.atDay n := by
  intro x hx
  let w : Assignment := fun i => if i = n then ⟨x, hx⟩ else half
  have hw : w ∈ stream.atDay n := by
    intro i hi
    simp [w, ne_of_lt hi, half]
  exact ⟨w, hw, by simp [value, PropExpr.fold, w]⟩

theorem no_finite_projection : ¬ Nonempty (FiniteProjectionStream stream value) := by
  classical
  rintro ⟨fp⟩
  let S : Finset Formula := {.atom 0}
  apply Set.Icc_infinite (show (0 : ℚ) < 1 by norm_num)
  refine ((fp.proj 0 S).finite_toSet.image (fun v => v (.atom 0))).subset ?_
  intro x hx
  obtain ⟨w, hw, rfl⟩ := fresh_range 0 hx
  obtain ⟨v, hv, he⟩ := fp.proj_complete 0 S w hw
  exact ⟨v, hv, (he (.atom 0) (by simp [S])).symm⟩

/-- Despite the failure of finite projections, one market learns the value
of each fixed atom. The convergence date may depend on the atom. -/
theorem learns_each_atom :
    ∃ P : Market Formula ℚ,
      IsLogicalInductorStream stream value (completeEfficiencyClass.toTraderClass P) P ∧
      SatisfiesCompleteLIA stream value P ∧
      ∀ i : ℕ, ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, |P n (.atom i) - 1 / 2| < ε := by
  obtain ⟨P, hli, hcore⟩ := core_lia_exists_bounded survives (fun w _ => unit w)
  refine ⟨P, hli, hcore, ?_⟩
  intro i ε he
  have both : ∀ n ≥ i + 1, ∀ w ∈ stream.atDay n,
      value w (.atom i) + value w (.atom i) = 1 := by
    intro n hn w hw
    norm_num [value, PropExpr.fold, hw i hn]
  obtain ⟨N, hN⟩ := hcore.negation _ _ _ both (2 * ε) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := abs_lt.mp (hN n hn)
  exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The very same stream admits no market safe against unrestricted traders.
The fresh formula (¬a → a) has degree min(1, 2a), so zero is possible today
and one is certain tomorrow. -/
theorem no_unrestricted_market (P : Market Formula ℚ) :
    ¬ IsLogicalInductorStream stream value Set.univ P := by
  let φ (i : ℕ) := Formula.imp (.neg (.atom i)) (.atom i)
  refine OpenFrontier.no_unrestricted_market survives φ Nat.succ
    (fun _ w _ => unit w _) ?_ ?_ P
  · intro n
    obtain ⟨w, hw, he⟩ := fresh_range n (show (0 : ℚ) ∈ Set.Icc 0 1 by simp)
    change (w n).val = 0 at he
    exact ⟨w, hw, by norm_num [φ, Formula.imp, value, PropExpr.fold, he]⟩
  · intro n w hw
    norm_num [φ, Formula.imp, value, PropExpr.fold, hw n (Nat.lt_succ_self n)]

end Rati.LogicalInduction.GradedClaims.Lukasiewicz
