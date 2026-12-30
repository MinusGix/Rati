/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchLimit

/-!
# The universal price of a mistake budget

With `d` possible mistakes left, endpoint demands never exceed `5 · 5^d`
separately or `6 · 5^d` in total. Prove the bounds together. Give the
consistent child its full remaining budget. The other child, if possible,
spends a mistake and can therefore ask for at most `5^d` on either side.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {n : ℕ} {p v B C G : R} {b : Bool} {q : Portfolio Unit R}
  {P : Market Unit R} {S : Set Path} {M : Rule (Unit → R)} {A : Rule (Bool → R)}
  {d : ℕ} {f : Rule Bool}

theorem errors_online (online : Online f) : Online (errors f) := by
  intro x y n same
  unfold errors
  congr 1
  apply Finset.filter_congr
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [same i lt, online x y i (same.mono lt.le)]

private def Within (a : Bool → R) (M : R) : Prop :=
  (∀ b, a b ≤ 5 * M) ∧ total a ≤ 6 * M

private theorem Within.pull_le {a : Bool → R} (cap : Within a B) (nn : 0 ≤ B)
    (y b : Bool) : pull y a b ≤ 5 * B := by
  unfold pull
  split <;> linarith [cap.1 b, cap.2]

private theorem Within.combine {a p : Bool → R} (cap : Within a B) (nn : 0 ≤ B)
    (y : Bool) (small : ∀ b, p b ≤ max B (pull y a b)) : Within p B := by
  refine ⟨fun b => (small b).trans
    (max_le (by linarith) (cap.pull_le nn y b)), ?_⟩
  have le : total (pull y a) ≤ 6 * B := (pull_total y a).le.trans cap.2
  unfold total at le ⊢
  refine (add_le_add (small true) (small false)).trans ?_
  rcases max_choice B (pull y a true) with eq | eq <;> rw [eq] <;>
    rcases max_choice B (pull y a false) with e | e <;> rw [e] <;>
    linarith [cap.pull_le nn y true, cap.pull_le nn y false]

private theorem need_bound (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (online : Online f) (fits : ∀ y ∈ S, ∀ i, errors f y i ≤ d)
    (hx : x ∈ S) (h n : ℕ) :
    Within (need R S h x n) (5 ^ (d - errors f x n)) := by
  induction h generalizing x n with
  | zero =>
    have one : 1 ≤ (5 : R) ^ (d - errors f x n) := one_le_pow₀ (by norm_num)
    refine ⟨fun b => ?_, ?_⟩ <;> simp only [need, total] <;> linarith
  | succ h ih =>
    let B : R := 5 ^ (d - errors f x n)
    let j := f x n
    have one : 1 ≤ B := one_le_pow₀ (by norm_num)
    have nn := zero_le_one.trans one
    have count (y) (same : Same y x n) : errors f y (n+1) =
        errors f x n + if j = y n then 0 else 1 := by
      rw [errors_succ, online y x n same, errors_online online y x n same]
    have dominant : ∃ a, Within a B ∧ ∀ y ∈ child S x n j, need R S h y (n+1) = a := by
      by_cases live : (child S x n j).Nonempty
      · obtain ⟨y, hy⟩ := live
        have bound := ih hy.1.1 (n+1)
        rw [count y hy.1.2, hy.2, ite_eq_left rfl, Nat.add_zero] at bound
        exact ⟨_, bound, fun z hz => need_online R S h z y _
          ((hz.1.2.trans hy.1.2.symm).next (hz.2.trans hy.2.symm))⟩
      exact ⟨fun _ => 0, ⟨fun _ => by positivity, by unfold total; linarith⟩,
        fun y hy => (live ⟨y, hy⟩).elim⟩
    obtain ⟨a, cap, hit⟩ := dominant
    refine cap.combine nn j fun b =>
      need_succ_le.mpr ⟨one.trans (le_max_left ..), fun y hy same => ?_⟩
    by_cases correct : j = y n
    · rw [hit y ⟨⟨hy, same⟩, correct.symm⟩, ← correct]
      exact le_max_right ..
    have limit := fits y hy (n+1)
    have eq := count y same
    rw [ite_eq_right correct] at eq
    have exponent : d - errors f x n = d - errors f y (n+1) + 1 := by omega
    apply le_trans _ (le_max_left ..)
    have le := (ih hy (n+1)).pull_le (by positivity) (y n) b
    unfold B
    rw [exponent, pow_succ, mul_comm]
    exact le


theorem affordable_of_errors (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (online : Online f) (fits : ∀ y ∈ S, ∀ i, errors f y i ≤ d) :
    Affordable S ((6 : R) * 5 ^ d) := by
  intro x hx h
  simpa using (need_bound R online fits hx h 0).2

theorem finance_of_errors (lub : HasSuprema R) (online : Online f)
    (fits : ∀ y ∈ S, ∀ i, errors f y i ≤ d) :
    Finance S ((6 : R) * 5 ^ d) :=
  (finance_iff_affordable lub).mpr (affordable_of_errors R online fits)

theorem finance_of_errors_slack [Archimedean R] (online : Online f)
    (fits : ∀ y ∈ S, ∀ i, errors f y i ≤ d) {δ : R} (pos : 0 < δ) :
    Finance S (6 * 5 ^ d + δ) :=
  (affordable_of_errors R online fits).slack pos

theorem offline_slack [Archimedean R] (x : Path) {δ : R} (pos : 0 < δ) :
    Finance {x} (6 + δ) := by
  have zero : ∀ y ∈ ({x} : Set Path), ∀ i, errors (fun _ => x) y i ≤ 0 := by
    rintro y rfl i
    simp [errors]
  simpa using finance_of_errors_slack (fun _ _ _ _ => rfl) zero pos

end Rati.LogicalInduction.Branching.Odds
