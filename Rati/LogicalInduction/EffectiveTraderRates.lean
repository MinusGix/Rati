/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderDiagonal
import Rati.LogicalInduction.EffectiveTraderExistence
import Rati.LogicalInduction.EffectiveTraderSubsequence

/-!
# What can a program certify about a safe quote?

On the stream revealing one true bit per day, the new quotes tend to one.
Every recognizable set of sound lower bounds for those same quotes stays
uniformly away from one on a tail. This ceiling on each recognizer, together
with bounded total discount, is equivalent to safety on the new claims.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal

open OpenFrontier
open scoped Groups.Program
open Groups.Program (sub_prim le_prim)

variable {P : Market ℕ ℚ} {f : ℕ → ℕ}

/-- Each program has its own ceiling and starting date. It can skip
arbitrarily many days and issue any number of lower bounds per day. -/
def Ceiling (P : Market ℕ ℚ) : Prop :=
  ∀ R : ℕ × ℚ → Prop, REPred R → (∀ n q, R (n, q) → q ≤ P n n) →
    ∃ b : ℚ, b < 1 ∧ ∃ m : ℕ, ∀ n ≥ m, ∀ q, R (n, q) → q ≤ b

open Computable in
theorem ceiling_iff : Ceiling P ↔ ¬ Fast (discount P) := by
  constructor
  · rintro roof ⟨g, comp, inc, low⟩
    let R (x : ℕ × ℚ) := ∃ k, g k = x.1 ∧ 1 - (1 / 2 : ℚ) ^ (2 * k) = x.2
    have re : REPred R := by
      have date : REPred fun x : (ℕ × ℚ) × ℕ => g x.2 = x.1.1 :=
        re_comp (p := fun p : ℕ × ℕ => p.1 = p.2) Primrec.eq.computablePred.to_re
          ((comp.comp snd).pair (fst.comp fst))
      have quote : REPred fun x : (ℕ × ℚ) × ℕ =>
          1 - (1 / 2 : ℚ) ^ (2 * x.2) = x.1.2 :=
        re_comp (p := fun p : ℚ × ℚ => p.1 = p.2) Primrec.eq.computablePred.to_re
          ((sub_prim.to_comp.comp (const 1) (rate_prim.to_comp.comp snd)).pair (snd.comp fst))
      exact re_exists (p := fun x : ℕ × ℚ => fun k => g k = x.1 ∧
        1 - (1 / 2 : ℚ) ^ (2 * k) = x.2) (re_and date quote)
    have sound : ∀ n q, R (n, q) → q ≤ P n n := by
      rintro n q ⟨k, rfl, rfl⟩
      exact sub_le_comm.mp (low k)
    obtain ⟨b, below, m, high⟩ := roof R re sound
    obtain ⟨k, lt⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr below)
      (by norm_num : (1 / 2 : ℚ) < 1)
    let t := max k m
    have large : k ≤ 2 * t := by omega
    have h := high (g t) ((le_max_right _ m).trans (inc.id_le t)) _ ⟨t, rfl, rfl⟩
    exact ((pow_le_pow_of_le_one (by norm_num) (by norm_num) large).trans_lt lt).not_ge
      (sub_le_comm.mp h)
  intro slow R re sound
  by_contra! cofinal
  let p (k n : ℕ) := ∃ q, R (n, q) ∧ 1 - (1 / 2 : ℚ) ^ (2 * k) < q
  have re' : REPred fun x : ℕ × ℕ => p x.1 x.2 := by
    have claim : REPred fun x : (ℕ × ℕ) × ℚ => R (x.1.2, x.2) :=
      re_comp re ((snd.comp fst).pair snd)
    have good : REPred fun x : (ℕ × ℕ) × ℚ => 1 - (1 / 2 : ℚ) ^ (2 * x.1.1) < x.2 :=
      (re_comp (p := fun x : ℚ × ℚ => ¬ x.1 ≤ x.2)
        (PrimrecPred.computablePred le_prim.not).to_re
        (snd.pair (sub_prim.to_comp.comp (const 1) (rate_prim.to_comp.comp (fst.comp fst))))).of_eq
          fun _ => not_le
    exact re_exists (p := fun x : ℕ × ℕ => fun q => R (x.2, q) ∧
      1 - (1 / 2 : ℚ) ^ (2 * x.1) < q) (re_and claim good)
  have often (k m : ℕ) : ∃ n ≥ m, p k n :=
    cofinal _ (sub_lt_self _ (by positivity : 0 < (1 / 2 : ℚ) ^ (2 * k))) m
  obtain ⟨g, comp, inc, high⟩ := select_re re' often
  refine slow ⟨g, comp, inc, fun k => ?_⟩
  obtain ⟨q, cert, lt⟩ := high k
  exact sub_le_comm.mpr (lt.le.trans (sound _ _ cert))

theorem criterion (unit : ∀ n, 0 ≤ P n n ∧ P n n ≤ 1) :
    IsLogicalInductorStream bits bitPayoff traders P ↔
      FiniteCost (discount P) ∧ ¬ Fast (discount P) := by
  rw [safe_iff unit, bounded_iff_not_fast (d := discount P)
    (fun n => sub_nonneg.mpr (unit n).2)]

theorem certificates (unit : ∀ n, 0 ≤ P n n ∧ P n n ≤ 1) :
    IsLogicalInductorStream bits bitPayoff traders P ↔
      FiniteCost (discount P) ∧ Ceiling P := by
  rw [criterion unit, ceiling_iff]

/-- The two restrictions survive trading arbitrary finite portfolios. -/
theorem rates (unit : ∀ n j, 0 ≤ P n j ∧ P n j ≤ 1)
    (safe : IsLogicalInductorStream bits bitPayoff (schedules ℕ) P) :
    FiniteCost (discount P) ∧ Ceiling P :=
  (certificates fun n => unit n n).mp (fun T mem => safe T (traders_subset mem))

open Computable in
/-- Even restricting to an unbounded computable sample cannot make
the diagonal quotes uniformly lower semicomputable. -/
theorem no_lower_cuts (cost : FiniteCost (discount P)) (roof : Ceiling P)
    (comp : Computable f) (late : ∀ m, ∃ k, m ≤ f k) :
    ¬ REPred (fun x : ℕ × ℚ => x.2 < P (f x.1) (f x.1)) := by
  intro test
  let R (x : ℕ × ℚ) := ∃ k, f k = x.1 ∧ x.2 < P (f k) (f k)
  have re : REPred R := by
    have date : REPred fun x : (ℕ × ℚ) × ℕ => f x.2 = x.1.1 :=
      re_comp (p := fun p : ℕ × ℕ => p.1 = p.2) Primrec.eq.computablePred.to_re
        ((comp.comp snd).pair (fst.comp fst))
    have quote : REPred fun x : (ℕ × ℚ) × ℕ => x.1.2 < P (f x.2) (f x.2) :=
      re_comp (p := fun x : ℕ × ℚ => x.2 < P (f x.1) (f x.1))
        (f := fun x : (ℕ × ℚ) × ℕ => (x.2, x.1.2)) test (snd.pair (snd.comp fst))
    exact re_exists (p := fun x : ℕ × ℚ => fun k => f k = x.1 ∧ x.2 < P (f k) (f k))
      (re_and date quote)
  have sound : ∀ n q, R (n, q) → q ≤ P n n := by
    rintro n q ⟨k, rfl, lt⟩
    exact lt.le
  obtain ⟨b, below, m, cap⟩ := roof R re sound
  obtain ⟨r, h, low⟩ := cost.small m (half_pos (sub_pos.mpr below))
  obtain ⟨k, hk⟩ := late r
  have high : b < P (f k) (f k) := by
    have bound := low _ hk
    unfold discount at bound
    linarith
  obtain ⟨q, near, good⟩ := exists_between high
  exact near.not_ge (cap _ (h.trans hk) q ⟨k, rfl, good⟩)

open Computable in
theorem no_sample (cost : FiniteCost (discount P)) (roof : Ceiling P)
    (comp : Computable f) (late : ∀ m, ∃ k, m ≤ f k) :
    ¬ Computable (fun k => P (f k) (f k)) := by
  intro sample
  apply no_lower_cuts cost roof comp late
  exact (re_comp (p := fun x : ℚ × ℚ => ¬ x.1 ≤ x.2)
    (f := fun x : ℕ × ℚ => (P (f x.1) (f x.1), x.2))
    (PrimrecPred.computablePred le_prim.not).to_re ((sample.comp fst).pair snd)).of_eq
      fun _ => not_le

theorem rates_complete :
    ∃ P : Market ℕ ℚ, Complete.SatisfiesCompleteLIA bits bitPayoff P ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P ∧
      FiniteCost (discount P) ∧ Ceiling P ∧ ¬ Computable (fun n => P n n) := by
  obtain ⟨P, core, safe, _⟩ := bits_complete
  obtain ⟨cost, roof⟩ := rates core.unit safe
  exact ⟨P, core, safe, cost, roof, no_sample cost roof Computable.id (fun m => ⟨m, le_rfl⟩)⟩

end Rati.LogicalInduction.Universal.Effective.Diagonal
