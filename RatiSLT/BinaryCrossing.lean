/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryMixture

/-!
# A maximal inequality on binary records

A nonnegative weight q on the binary tree can decrease when split
between its children. Suppose q dominates the true record probability
whenever an event occurs between times k and m. Then the chance that
the event ever occurs on this interval is at most the total weight
at time k. The proof charges only the first occurrence on each path.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning MeasureTheory Set

structure SuperWeight (q : Weight) : Prop where
  nonneg : ∀ n a, 0 ≤ q n a
  split : ∀ n a, q (n + 1) (follow a true) + q (n + 1) (follow a false) ≤ q n a

abbrev Events := (n : ℕ) → Row n → Prop

variable {k m n : ℕ} {p q : Weight} {E : Events}

def initial (h : k ≤ n) (a : Row n) : Row k := fun i => a (Fin.castLE h i)

def occurred (E : Events) (k : ℕ) (n : ℕ) (a : Row n) : Prop :=
  ∃ j, k ≤ j ∧ ∃ hj : j ≤ n, E j (initial hj a)

theorem sum_follow (f : Row (n + 1) → ℝ) :
    ∑ a, f a = ∑ a : Row n, (f (follow a true) + f (follow a false)) := by
  rw [← (Fin.snocEquiv (n := n) (fun _ => Bool)).sum_comp f, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, Fin.snocEquiv_apply, follow]

theorem occurred_follow (a : Row n) (b : Bool) :
    occurred E k (n + 1) (follow a b) ↔
      occurred E k n a ∨ (k ≤ n + 1 ∧ E (n + 1) (follow a b)) := by
  have he {j : ℕ} (hj : j ≤ n) :
      initial (Nat.le_succ_of_le hj) (follow a b) = initial hj a := by
    funext i
    exact Fin.snoc_castSucc (α := fun _ => Bool) b a (Fin.castLE hj i)
  constructor
  · rintro ⟨j, hk, hj, ht⟩
    rcases hj.eq_or_lt with rfl | hl
    · exact Or.inr ⟨hk, ht⟩
    · exact Or.inl ⟨j, hk, Nat.le_of_lt_succ hl, by rwa [he (Nat.le_of_lt_succ hl)] at ht⟩
  · rintro (⟨j, hk, hj, ht⟩ | ⟨hk, ht⟩)
    · exact ⟨j, hk, Nat.le_succ_of_le hj, by rwa [he]⟩
    · exact ⟨n+1, hk, le_rfl, ht⟩

open Classical in
private def stopped (p q : Weight) (E : Events) (k n : ℕ) (a : Row n) :=
  if occurred E k n a then p n a else q n a

private theorem stopped_bound (hp : Coherent p) (hq : SuperWeight q) (hkm : k ≤ m)
    (he : ∀ n, k ≤ n → n ≤ m → ∀ a, E n a → p n a ≤ q n a) :
    ∑ a, stopped p q E k m a ≤ ∑ a, q k a := by
  classical
  induction m, hkm using Nat.le_induction with
  | base =>
    refine Finset.sum_le_sum fun a _ => ?_
    rw [stopped]
    split_ifs with ht
    · obtain ⟨j, hk, hj, hv⟩ := ht
      obtain rfl := hk.antisymm hj
      exact he _ le_rfl le_rfl a hv
    · exact le_rfl
  | succ m hkm ih =>
    rw [sum_follow]
    refine le_trans (Finset.sum_le_sum fun a _ => ?_)
      (ih fun n hk hn => he n hk (Nat.le_succ_of_le hn))
    by_cases ht : occurred E k m a
    · simp only [stopped, occurred_follow, ht, true_or, ite_true, hp.split, le_refl]
    have hu (b : Bool) : stopped p q E k (m + 1) (follow a b) ≤ q (m+1) (follow a b) := by
      simp only [stopped, occurred_follow, ht, false_or]
      split_ifs with hh
      · exact he _ hh.1 le_rfl _ hh.2
      · exact le_rfl
    exact (add_le_add (hu true) (hu false)).trans ((hq.split _ _).trans_eq
      (by simp [stopped, ht]))

open Classical in
/-- The interval length is arbitrary. No factor proportional to the
number of possible stopping times enters this bound. -/
theorem crossing_bound (hp : Coherent p) (hq : SuperWeight q) (hkm : k ≤ m)
    (he : ∀ n, k ≤ n → n ≤ m → ∀ a, E n a → p n a ≤ q n a) :
    ∑ a, (if occurred E k m a then p m a else 0) ≤ ∑ a, q k a := by
  classical
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (stopped_bound hp hq hkm he)
  rw [stopped]
  split_ifs
  · exact le_rfl
  · exact hq.nonneg _ _

theorem crossing_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Bool} {D : (j : ℕ) → ProbDist (Row j) ℝ}
    (hX : MeasurePreserving (history X m) P (D m).toPMF.toMeasure)
    (hp : Coherent (fun j a => D j a)) (hq : SuperWeight q) (hkm : k ≤ m)
    (he : ∀ n, k ≤ n → n ≤ m → ∀ a, E n a → D n a ≤ q n a) :
    P.real {ω | ∃ n ∈ Icc k m, E n (history X n ω)} ≤ ∑ a, q k a := by
  let S := {a : Row m | occurred E k m a}
  have hm : MeasurableSet S := S.toFinite.measurableSet
  have hs : {ω | ∃ n ∈ Icc k m, E n (history X n ω)} = history X m ⁻¹' S := by
    ext ω
    exact ⟨fun ⟨n, hn, h⟩ => ⟨n, hn.1, hn.2, h⟩,
      fun ⟨n, hk, hn, h⟩ => ⟨n, ⟨hk, hn⟩, h⟩⟩
  rw [hs, hX.measureReal_preimage hm.nullMeasurableSet, ← integral_indicator_one hm,
    ProbDist.integral_toPMF, ProbDist.expect]
  refine le_trans (le_of_eq ?_) (crossing_bound hp hq hkm (E := E) he)
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : occurred E k m a <;> simp [Set.indicator, S, ha]

end Rati.SLT.BinaryEvidence
