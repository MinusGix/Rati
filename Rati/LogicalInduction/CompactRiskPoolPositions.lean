/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRisk

/-!
# Reusing part of the loss budget

A fixed fraction suffices. Only claims with eligible gaps need to
release the risk and no rate of recovery is required.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

variable {E : ℕ × Φ → ℚ → Prop} {T : Finset (ℕ × Φ)} {y e : ℕ × Φ → ℚ}
  {k r : ℕ} {ρ : ℚ}

/-- A position with any local eligibility rule for each cell and reward.
This includes both absolute gaps and gaps in units of remaining loss. -/
def Basket (W : WorldStream World) (eval : World → Φ → ℚ)
    (E : ℕ × Φ → ℚ → Prop) (m : ℕ) (S : Finset (ℕ × Φ)) (x d : ℕ × Φ → ℚ) :=
  Feasible W eval S x ∧ ∀ i ∈ S, m ≤ i.1 ∧ E i (d i)

/-- Some fixed fraction of the account becomes available again for
each eligible basket. The recovery time can depend on the basket. -/
def Releases (W : WorldStream World) (eval : World → Φ → ℚ)
    (E : ℕ × Φ → ℚ → Prop) (m : ℕ) :=
  ∃ ρ : ℚ, 0 < ρ ∧ ∀ S x d, Basket W eval E m S x d →
    ∃ N, ∀ n ≥ N, ∀ w ∈ W.atDay n, ∑ i ∈ S, x i * loss eval n w i ≤ 1 - ρ

theorem Basket.earlier (ok : Basket W eval E m S x d) (early : k ≤ m) :
    Basket W eval E k S x d :=
  ⟨ok.1, fun i hi => ⟨early.trans (ok.2 i hi).1, (ok.2 i hi).2⟩⟩

/-- The second basket uses only the released fraction. Before the
cutoff its risk is zero, afterwards the first basket leaves room. -/
private theorem join (left : Basket W eval E m S x d)
    (right : Basket W eval E r T y e) (late : m ≤ r) (pos : 0 < ρ)
    (past : ∀ i ∈ S, i.1 < r)
    (room : ∀ n ≥ r, ∀ w ∈ W.atDay n, ∑ i ∈ S, x i * loss eval n w i ≤ 1 - ρ) :
    ∃ U X A, Basket W eval E m U X A ∧
      ∑ i ∈ U, X i * A i = (∑ i ∈ S, x i * d i) + ρ * ∑ i ∈ T, y i * e i := by
  classical
  have apart : Disjoint S T := disjoint_left.mpr fun i hi hj =>
    (past i hi).not_ge (right.2 i hj).1
  let X i := if i ∈ S then x i else ρ * y i
  let A i := if i ∈ S then d i else e i
  have absent (i) (hi : i ∈ T) : i ∉ S := disjoint_right.mp apart hi
  have split (f : ℕ × Φ → ℚ) : ∑ i ∈ S ∪ T, X i * f i =
      (∑ i ∈ S, x i * f i) + ρ * ∑ i ∈ T, y i * f i := by
    rw [sum_union apart, mul_sum]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by simp [X, hi])
      (sum_congr rfl fun i hi => by simp [X, absent i hi, mul_assoc])
  refine ⟨S ∪ T, X, A, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hs | ht
    · simpa only [X, ite_eq_left hs] using left.1.1 i hs
    simpa only [X, ite_eq_right (absent i ht)] using mul_nonneg pos.le (right.1.1 i ht)
  · intro n w hw
    rw [split]
    rcases lt_or_ge n r with early | after
    · have zero : ∑ i ∈ T, y i * loss eval n w i = 0 :=
        sum_eq_zero fun i hi => by simp [loss, (early.trans_le (right.2 i hi).1).not_ge]
      simpa only [zero, mul_zero, add_zero] using left.1.2 n w hw
    exact (add_le_add (room n after w hw)
      (mul_le_of_le_one_right pos.le (right.1.2 n w hw))).trans_eq (sub_add_cancel ..)
  · intro i hi
    rcases mem_union.mp hi with hs | ht
    · simpa only [A, ite_eq_left hs] using left.2 i hs
    simpa only [A, ite_eq_right (absent i ht)] using (right.earlier late).2 i ht
  rw [split]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by simp [A, hi])
    (congrArg (ρ * ·) (sum_congr rfl fun i hi => by simp [A, absent i hi]))

/-- Failure of arbitrarily small tail bounds permits arbitrarily
large finite values, even when only a fraction can be reinvested. -/
theorem Releases.grow (release : Releases W eval E k)
    (next : ∀ n, ∃ T y e, Basket W eval E n T y e ∧ B < ∑ i ∈ T, y i * e i)
    (pos : 0 < B) (m : ℕ) (goal : ℚ) :
    ∃ S x d, Basket W eval E m S x d ∧ goal ≤ ∑ i ∈ S, x i * d i := by
  obtain ⟨ρ, rp, renew⟩ := release
  let a := max k m
  have many (t : ℕ) :
      ∃ S x d, Basket W eval E a S x d ∧ t * (ρ * B) ≤ ∑ i ∈ S, x i * d i := by
    induction t with
    | zero => exact ⟨∅, 0, 0, by simp [Basket, Feasible], by simp⟩
    | succ t ih =>
      obtain ⟨S, x, d, left, large⟩ := ih
      obtain ⟨N, small⟩ := renew S x d (left.earlier (le_max_left ..))
      let r := max (max a N) (S.sup fun i => i.1 + 1)
      have an : a ≤ r ∧ N ≤ r := max_le_iff.mp (le_max_left ..)
      have past (i) (hi : i ∈ S) : i.1 < r :=
        (le_sup (f := fun i => i.1 + 1) hi).trans (le_max_right ..)
      obtain ⟨T, y, e, right, gain⟩ := next r
      obtain ⟨U, X, A, ok, eq⟩ := join left right an.1 rp past
        (fun n hn => small n (an.2.trans hn))
      refine ⟨U, X, A, ok, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, eq]
      exact add_le_add large (mul_le_mul_of_nonneg_left gain.le rp.le)
  obtain ⟨t, big⟩ := exists_nat_gt (goal / (ρ * B))
  obtain ⟨S, x, d, ok, total⟩ := many t
  exact ⟨S, x, d, ok.earlier (le_max_right ..),
    ((div_lt_iff₀ (mul_pos rp pos)).mp big).le.trans total⟩

/-- No requirement is made of claims for which every sufficiently
late eligible cell is absent. The start here is common to all claims. -/
theorem releases_of_fading
    (fade : ∀ i l, m ≤ i.1 → E i l → ∀ ε : ℚ, 0 < ε →
      ∃ n, ∀ w ∈ W.atDay n, 1 - eval w i.2 ≤ ε) :
    Releases W eval E m := by
  refine ⟨1/2, by norm_num, fun S x d ok => ?_⟩
  let M := ∑ i ∈ S, x i
  have nn : 0 ≤ M := sum_nonneg ok.1.1
  let ε := (1/2 : ℚ) / (M + 1)
  have ep : 0 < ε := div_pos (by norm_num) (by linarith)
  have per (i) : ∃ n, i ∈ S → ∀ w ∈ W.atDay n, 1 - eval w i.2 ≤ ε := by
    by_cases hi : i ∈ S
    · obtain ⟨n, small⟩ := fade i (d i) (ok.2 _ hi).1 (ok.2 _ hi).2 ε ep
      exact ⟨n, fun _ => small⟩
    exact ⟨0, fun mem => (hi mem).elim⟩
  choose date small using per
  refine ⟨S.sup date, fun n hn w hw => ?_⟩
  calc
    _ ≤ ∑ i ∈ S, x i * ε := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ok.1.1 i hi)
      unfold loss
      split
      · exact small i hi w (W.anti ((le_sup hi).trans hn) hw)
      exact ep.le
    _ = M * ε := (sum_mul ..).symm
    _ ≤ 1 - 1/2 := by
      have exact : (M + 1) * ε = 1/2 := mul_div_cancel₀ _ (by linarith : M + 1 ≠ 0)
      linarith only [exact, ep]

theorem Fades.releases (fade : Fades W eval) : Releases W eval E m :=
  releases_of_fading (fun i _ _ _ => fade i.2)

theorem positions_of_fades (fade : Fades W eval)
    (fail : ¬ ∀ ε : ℚ, 0 < ε → ∃ n, Cap W eval D c n ε) (m : ℕ) (B : ℚ) :
    ∃ S x d, Position W eval D c m S x d ∧ B ≤ ∑ i ∈ S, x i * d i := by
  unfold Cap at fail
  push Not at fail
  obtain ⟨ε, ep, next⟩ := fail
  let E := fun i l => Open W eval i ∧ Hole (D i.1 i.2) c l
  exact (fade.releases (m := 0) (E := E)).grow next ep m B

end Risk

end Rati.LogicalInduction.Compact
