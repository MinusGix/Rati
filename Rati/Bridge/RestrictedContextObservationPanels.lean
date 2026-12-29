/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservationCube

/-!
# Two indistinguishable teachers

The main rows of the table are one parity class of m bits. There are
also r extra rows. A record forgets which of two inputs was requested.
The queries compare one bit with a reference bit, one extra row with a
bit and all earlier extra rows, and finally an event with its complement.
Optionally a distinguished bit gets the reference bit and all extra rows.
Each individual claim depends on at most one of the m bits. Every panel
of fewer than m claims therefore has identical laws in the two tables.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset
namespace Parity

variable {m : ℕ} (a : Fin m) (r : ℕ) (b : Bool) (high : Option (Fin m))

abbrev Rows (m r : ℕ) (b : Bool) := Cube m b ⊕ Fin r

abbrev Query (m r : ℕ) := Fin m ⊕ Fin r ⊕ Unit

/-- The single memory state whose feasibility the teacher must identify. -/
def eraseInput (_ : Bool) := ()

/-- The bit read by a comparison, if the claim uses a bit at all. -/
def index (q : Bool × Query m r) : Fin m :=
  match q.2 with
  | .inl i => if q.1 then i else a
  | .inr (.inl _) => a
  | .inr (.inr _) => high.getD a

/-- On an extra row the answer is independent of the parity block. -/
def answer (w : Rows m r b) (q : Bool × Query m r) : Bool :=
  match w, q.2 with
  | .inl x, .inl _ => x.val (index a r high q)
  | .inr _, .inl i => if q.1 then false else decide (high = some i)
  | .inl x, .inr (.inl _) => if q.1 then false else x.val a
  | .inr k, .inr (.inl j) => if q.1 then decide (k = j) else decide (k < j)
  | .inl x, .inr (.inr _) =>
    if q.1 then !(x.val (high.getD a)) else x.val (high.getD a)
  | .inr _, .inr (.inr _) => !q.1

theorem rows_card (pos : 0 < m) :
    Fintype.card (Rows m r b) = 2 ^ (m - 1) + r := by
  rw [Fintype.card_sum, cardinal pos, Fintype.card_fin]

/-- Both teachers are uniform. Their weights carry no information about the
particular positive weighting that would make the market feasible. -/
def survey : Sample (Rows m r b) (Bool × Query m r) where
  support := univ
  table := answer a r b high
  weight := fun _ => ((Fintype.card (Rows m r b) : ℚ))⁻¹
  pos w _ := by
    have : Nonempty (Rows m r b) := ⟨w⟩
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem normalized :
    (∑ w ∈ (survey a r b high).support, (survey a r b high).weight w) = 1 := by
  have pos : 0 < Fintype.card (Rows m r b) := by
    rw [rows_card r b (lt_of_le_of_lt (Nat.zero_le _) a.isLt)]
    positivity
  simp only [survey, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr pos.ne')

private def exchange (j : Fin m) : Rows m r false ≃ Rows m r true :=
  Equiv.sumCongr (swap j) (Equiv.refl _)

private theorem preserved (j : Fin m) (w : Rows m r false) (q : Bool × Query m r)
    (skip : index a r high q ≠ j) :
    answer a r false high w q = answer a r true high (exchange r j w) q := by
  rcases w with x | k
  · rcases q with ⟨side, i | l | u⟩
    · exact (ite_eq_right skip).symm
    · change a ≠ j at skip
      change (if side then false else x.val a) = if side then false else flip j x.val a
      rw [flip, ite_eq_right skip]
    · change high.getD a ≠ j at skip
      change (if side then !(x.val (high.getD a)) else x.val (high.getD a)) =
        if side then !(flip j x.val (high.getD a)) else flip j x.val (high.getD a)
      rw [flip, ite_eq_right skip]
  rcases q with ⟨_, _ | _ | _⟩ <;> rfl

/-- Uniform laws agree on every panel of fewer than m claims, even if
several columns read the same bit or involve the extra rows. -/
theorem hidden {d : ℕ} (short : d < m) :
    Agree (survey a r false high) (survey a r true high) d := by
  classical
  intro panel size
  let used := (panel.map fun p => index a r high p.1).toFinset
  have few : used.card < (univ : Finset (Fin m)).card := by
    rw [card_univ, Fintype.card_fin]
    apply lt_of_le_of_lt (List.toFinset_card_le _)
    rw [List.length_map]
    exact lt_of_le_of_lt size short
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card few
  have eq (w : Rows m r false) :
      Matches (answer a r false high w) panel ↔
        Matches (answer a r true high (exchange r j w)) panel := by
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    have skip : index a r high p.1 ≠ j := fun e =>
      hj (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, e⟩))
    rw [preserved a r high j w _ skip]
  unfold mass
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (exchange r j) _ _ fun w => ?_
  simp only [survey, Fintype.card_congr (exchange r j), eq]
  split
  · next h => exact (ite_eq_left h).symm
  · next h => exact (ite_eq_right h).symm

/-- Unnormalized weighted prices within the parity block. -/
def price (μ : Rows m r b → ℚ) (i : Fin m) : ℚ :=
  ∑ x : Cube m b, μ (.inl x) * bit (x.val i)

/-- Total mass of the parity block. -/
def block (μ : Rows m r b → ℚ) : ℚ := ∑ x : Cube m b, μ (.inl x)

private theorem only_pair (p : Bool × Query m r → ℚ) :
    Reads eraseInput p ↔ ∀ z, p (true, z) = p (false, z) := by
  refine ⟨fun h z => h z rfl, fun h z x y _ => ?_⟩
  cases x <;> cases y <;> first | rfl | exact h z | exact (h z).symm

private theorem not_bit (v : Bool) : bit (!v) = 1 - bit v := by
  cases v <;> norm_num [bit]

/-- What the individual comparisons require of a pricing vector. -/
theorem equations (μ : Rows m r b → ℚ) :
    Reads eraseInput (total (survey a r b high) μ) ↔
      (∀ i, price r b μ i = price r b μ a + if high = some i then ∑ j, μ (.inr j) else 0) ∧
      (∀ j, μ (.inr j) = price r b μ a + ∑ k : Fin r with k < j, μ (.inr k)) ∧
      block r b μ - price r b μ (high.getD a) =
        price r b μ (high.getD a) + ∑ j, μ (.inr j) := by
  rw [only_pair]
  have first (i : Fin m) :
      total (survey a r b high) μ (true, .inl i) = price r b μ i := by
    simp [total, survey, answer, index, price, Fintype.sum_sum_type, bit]
  have reference (i : Fin m) :
      total (survey a r b high) μ (false, .inl i) =
        price r b μ a + if high = some i then ∑ j, μ (.inr j) else 0 := by
    by_cases h : high = some i <;>
      simp [total, survey, answer, index, price, Fintype.sum_sum_type, bit, h]
  have extra (j : Fin r) :
      total (survey a r b high) μ (true, .inr (.inl j)) = μ (.inr j) := by
    simp [total, survey, Fintype.sum_sum_type, answer, bit, mul_ite]
  have prefixPrice (j : Fin r) :
      total (survey a r b high) μ (false, .inr (.inl j)) =
        price r b μ a + ∑ k : Fin r with k < j, μ (.inr k) := by
    simp [total, survey, price, Fintype.sum_sum_type, answer, bit, mul_ite, sum_filter]
  have complement :
      total (survey a r b high) μ (true, .inr (.inr ())) =
        block r b μ - price r b μ (high.getD a) := by
    have zero : bit false = 0 := rfl
    simp [total, survey, block, price, Fintype.sum_sum_type, answer, zero, not_bit,
      mul_sub, sum_sub_distrib]
  have tailPrice :
      total (survey a r b high) μ (false, .inr (.inr ())) =
        price r b μ (high.getD a) + ∑ j, μ (.inr j) := by
    simp [total, survey, price, Fintype.sum_sum_type, answer, bit]
  simp only [Sum.forall, forall_const, first, reference, extra, prefixPrice, complement, tailPrice]

end Parity
end Rati.Bridge.RestrictedContext.Observation
